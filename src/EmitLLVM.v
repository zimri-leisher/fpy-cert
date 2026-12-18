From Stdlib Require Import ZArith String List.
From ExtLib Require Import Structures.Maps Structures.Monads.
From Flocq Require Import IEEE754.Binary.
From ITree Require Import ITree Basics.HeterogeneousRelations Eq.Eqit Eq.Rutt.
From Vellvm Require Import Floats IEEE754_extra Syntax Semantics Params ParamsV IPtrInfinite Interfaces.Memory.
From FpyCert Require Import Syntax State Denote.

Import ListNotations MonadNotation.
Local Open Scope string_scope.
Local Open Scope monad_scope.

#[local] Instance Pa : Params := @ParamsV IPZ IPZTheory.


(* Representation of Fpy values in LLVM *)

(* How the values of an Fpy type are represented in LLVM.
Int has no bound, so its representation has a width, and the emitter picks one which is
always wide enough. This way Int arithmetic is exact, as it is in Fpy. *)
Variant Rep : Set :=
    | R_Unit
    | R_Bool
    | R_Int (w : positive)
    | R_I64
    | R_F64
    .

Definition typ_of_rep (r : Rep) : typ :=
    match r with
    | R_Unit => TYPE_Void
    | R_Bool => TYPE_I 1
    | R_Int w => TYPE_I w
    | R_I64 => TYPE_I 64
    | R_F64 => TYPE_FP FP_double
    end.

Definition dtyp_of_rep (r : Rep) : dtyp :=
    match r with
    | R_Unit => DTYPE_Void
    | R_Bool => DTYPE_I 1
    | R_Int w => DTYPE_I w
    | R_I64 => DTYPE_I 64
    | R_F64 => DTYPE_FP FP_double
    end.

(* Fpy and Vellvm disagree on which NaN an addition returns, and neither language can
tell NaNs apart *)
Definition same_f64 (f f' : float) : Prop :=
    f = f' \/ (is_nan _ _ f = true /\ is_nan _ _ f' = true).

(* `value_rel r v d`: d is the LLVM value which represents v *)
Variant value_rel : Rep -> Value -> dvalue -> Prop :=
    | VR_Unit :
        value_rel R_Unit v_unit (DVALUE_Base DVALUE_None)
    | VR_Bool :
        forall b, value_rel R_Bool (v_bool b) (DVALUE_Base (DVALUE_I 1 (if b then Integers.one else Integers.zero)))
    | VR_Int :
        forall w x, value_rel (R_Int w) (v_int (Integers.signed x)) (DVALUE_Base (DVALUE_I w x))
    | VR_I64 :
        forall x, value_rel R_I64 (v_i64 x) (DVALUE_Base (DVALUE_I 64 x))
    | VR_F64 :
        forall f f', same_f64 f f' -> value_rel R_F64 (v_f64 f) (DVALUE_Base (DVALUE_Double f'))
    .


(* The host interface. The names and error codes are the ones of Fpy's wasm host.

declare void @panic(i32 code)       ends the program, never returns
declare i1 @tlm_bool(i64 chan)      current value of a telemetry channel
declare i64 @tlm_i64(i64 chan)
declare double @tlm_f64(i64 chan)

If a telemetry channel has no value, then the host ends the program instead of returning
from @tlm. Fpy's @tlm writes the value to memory, but a call to an external function can't
write to memory in Vellvm. *)

Definition overflow_code : Z := 12. (* ARITHMETIC_OVERFLOW *)
Definition inexact_code : Z := 21. (* Fpy doesn't have this one *)

(* Which function reads a telemetry channel of type ty, and the representation of its result.
Channels can't have the other types. *)
Definition tlm_func (ty : Ty) : option (string * Rep) :=
    match ty with
    | T_Bool => Some ("tlm_bool", R_Bool)
    | T_Int => Some ("tlm_i64", R_Int 64)
    | T_I64 => Some ("tlm_i64", R_I64)
    | T_F64 => Some ("tlm_f64", R_F64)
    | _ => None
    end.


(* Programs *)

Record LLVMProgram := {
    (* @main returns a value with this representation *)
    ret_rep : Rep;
    module : ll_toplevel_entities;
    }.

(* The initial state of Vellvm's interpreter *)
Definition init_state : FusedS :=
    (initial_state, ((Build_stack_frame Maps.empty None None, []), Maps.empty)).

(* The behavior of calling @main *)
Definition denote_llvm (p : LLVMProgram) : MCFGbot (Res dvalue) :=
    interpreter_gen (dtyp_of_rep (ret_rep p)) (Name "main") (Ret []) (module p).

(* f is the address of the function called `name` in p *)
Definition func_addr (p : LLVMProgram) (name : string) (f : dvalue) : Prop :=
    exists mem stack globals,
    eutt eq
        (interp_mcfg (build_global_environment (convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (module p))))) init_state)
        (Ret ((mem, (stack, globals)), tt)) /\
    Maps.lookup (Name name) globals = Some f.


(* Relation between Fpy and LLVM behavior *)

Definition dv_i (w : positive) (z : Z) : dvalue := DVALUE_Base (DVALUE_I w (Integers.repr z)).

(* Which LLVM event each Fpy event becomes: always a call to one of the host's functions.
There is no case for IllFormedE, so a tree with a type error is not related to any program.
There is also no case for LLVM's UB, OOM, exception and failure events, so a program
related to an Fpy tree never raises them. *)
Variant event_rel (ctx : tlm_ctx) (p : LLVMProgram) : prerel AllE MCFGEbot :=
    | ER_Overflow :
        forall f,
        func_addr p "panic" f ->
        event_rel ctx p void dvalue (inl1 (inl1 Overflow)) (inl1 (ExternalCall DTYPE_Void f [dv_i 32 overflow_code]))
    | ER_Inexact :
        forall f,
        func_addr p "panic" f ->
        event_rel ctx p void dvalue (inl1 (inl1 Inexact)) (inl1 (ExternalCall DTYPE_Void f [dv_i 32 inexact_code]))
    | ER_GetTlm :
        forall f chan ty name r,
        ctx (Integers.signed chan) = Some ty ->
        tlm_func ty = Some (name, r) ->
        func_addr p name f ->
        event_rel ctx p Value dvalue
            (inr1 (GetTlm (Integers.signed chan)))
            (inl1 (ExternalCall (dtyp_of_rep r) f [DVALUE_Base (DVALUE_I 64 chan)]))
    .

(* What we assume about the host: it answers a telemetry read with the representation of a
value of the channel's type. There is no case for panics, so nothing is assumed (or
proved) about what happens if @panic returns. *)
Variant answer_rel (ctx : tlm_ctx) : postrel AllE MCFGEbot :=
    | AR_GetTlm :
        forall z ty name r v call d,
        ctx z = Some ty ->
        tlm_func ty = Some (name, r) ->
        value_rel r v d ->
        answer_rel ctx Value dvalue (inr1 (GetTlm z)) v (inl1 call) d
    .

Definition result_rel (p : LLVMProgram) (v : Value) (r : Res dvalue) : Prop :=
    value_rel (ret_rep p) v (snd r).

(* rutt is eutt for trees which have different event types *)
Definition tree_rel (ctx : tlm_ctx) (p : LLVMProgram) : UnhandledTree -> MCFGbot (Res dvalue) -> Prop :=
    rutt (event_rel ctx p) (answer_rel ctx) (result_rel p).


(* Emitter *)

Variant EmitError :=
    | EE_IllTyped (msg : string)
    | EE_Unsupported (msg : string)
    .

(* Given the number of the next unused temporary, either fails or returns a result, the
instructions which compute it, and the new next unused temporary *)
Definition Emit (A : Type) : Type := Z -> EmitError + (A * code typ * Z).

#[local] Instance Monad_Emit : Monad Emit := {|
    ret _ a := fun n => inr (a, [], n);
    bind _ _ m k := fun n =>
        match m n with
        | inl err => inl err
        | inr (a, c1, n1) =>
            match k a n1 with
            | inl err => inl err
            | inr (b, c2, n2) => inr (b, (c1 ++ c2)%list, n2)
            end
        end
    |}.

Definition emit_error {A} (err : EmitError) : Emit A := fun _ => inl err.

(* An instruction whose result goes in a new temporary. Returns the temporary. *)
Definition emit_instr (i : instr typ) : Emit (exp typ) := fun n =>
    inr (EXP_Ident (ID_Local (Anon n)), [(IId (Anon n), i, [])], (n + 1)%Z).

Definition emit_op (e : exp typ) : Emit (exp typ) := emit_instr (INSTR_Op e).

Definition call (ret : typ) (func : string) (args : list (texp typ)) : instr typ :=
    INSTR_Call (ret, EXP_Ident (ID_Global (Name func))) (map (fun arg => (arg, [])) args) [] [].

(* Panics with `code` unless ok is true *)
Definition emit_check (ok : exp typ) (code : Z) : Emit unit := fun n =>
    inr (tt, [(IVoid 0, call TYPE_Void "check" [(TYPE_I 1, ok); (TYPE_I 32, EXP_Integer (Z.to_num_int code))], [])], n).

Definition i64 : typ := TYPE_I 64.
Definition i1 : typ := TYPE_I 1.
Definition double : typ := TYPE_FP FP_double.

Definition int_lit (z : Z) : exp typ := EXP_Integer (Z.to_num_int z).
Definition f64_lit (f : float) : exp typ :=
    EXP_Float (FS_hex FH_X (N.to_hex_uint (Z.to_N (Integers.unsigned (Float.to_bits f))))).

Definition f64_of_Z (z : Z) : float := BofZ 53 1024 eq_refl eq_refl z.
Definition f64_inf (neg : bool) : float := B754_infinity 53 1024 neg.

(* The smallest width whose signed range contains z *)
Definition int_width (z : Z) : positive :=
    Z.to_pos (1 + Z.log2_up (if (z <? 0)%Z then - z else z + 1)).

(* An integer of width `from` as an integer of width `to`, which has to be at least as wide *)
Definition emit_widen (from to : positive) (e : exp typ) : Emit (exp typ) :=
    if (from <? to)%positive
    then emit_op (OP_Conversion (CONV_Pure Sext) (TYPE_I from) e (TYPE_I to))
    else ret e.

Definition emit_add (r1 : Rep) (e1 : exp typ) (r2 : Rep) (e2 : exp typ) : Emit (Rep * exp typ) :=
    match r1, r2 with
    | R_Int w1, R_Int w2 =>
        (* one more bit is enough for any sum *)
        let w := (Pos.max w1 w2 + 1)%positive in
        a <- emit_widen w1 w e1 ;;
        b <- emit_widen w2 w e2 ;;
        sum <- emit_op (OP_IBinop (LLVMAst.Add false false) (TYPE_I w) a b) ;;
        ret (R_Int w, sum)
    | R_I64, R_I64 =>
        (* no overflow iff the sum is less than e1 exactly when e2 is negative *)
        sum <- emit_op (OP_IBinop (LLVMAst.Add false false) i64 e1 e2) ;;
        less <- emit_op (OP_ICmp false Slt i64 sum e1) ;;
        neg <- emit_op (OP_ICmp false Slt i64 e2 (int_lit 0)) ;;
        ok <- emit_op (OP_ICmp false LLVMAst.Eq i1 less neg) ;;
        emit_check ok overflow_code ;;
        ret (R_I64, sum)
    | R_F64, R_F64 =>
        sum <- emit_op (OP_FBinop FAdd [] double e1 e2) ;;
        ret (R_F64, sum)
    | _, _ => emit_error (EE_IllTyped "operands of +")
    end.

Definition emit_bin_op (op : BinOp) : Rep -> exp typ -> Rep -> exp typ -> Emit (Rep * exp typ) :=
    match op with
    | BinOp_Add => emit_add
    end.

(* Whether -2^63 <= f < 2^63 *)
Definition emit_f64_in_i64 (f : exp typ) : Emit (exp typ) :=
    ge <- emit_op (OP_FCmp FOge double f (f64_lit (f64_of_Z (- 2 ^ 63)))) ;;
    lt <- emit_op (OP_FCmp FOlt double f (f64_lit (f64_of_Z (2 ^ 63)))) ;;
    emit_op (OP_IBinop And i1 ge lt).

(* f as an i64, and whether converting that back to a double gives f again.
If f is out of range, then both are poison. *)
Definition emit_f64_to_i64 (f : exp typ) : Emit (exp typ * exp typ) :=
    i <- emit_op (OP_Conversion (CONV_Pure Fptosi) double f i64) ;;
    back <- emit_op (OP_Conversion (CONV_Pure Sitofp) i64 i double) ;;
    same <- emit_op (OP_FCmp FOeq double back f) ;;
    ret (i, same).

(* `cond ? a : b`. Unlike `and`, this is not poison if cond is false and a is poison. *)
Definition emit_select (cond a b : exp typ) : Emit (exp typ) :=
    emit_op (OP_Select (i1, cond) (i1, a) (i1, b)).

Definition emit_cast (ty : Ty) (r : Rep) (e : exp typ) : Emit (Rep * exp typ) :=
    match ty, r with
    (* No-op casts *)
    | T_Unit, R_Unit
    | T_Bool, R_Bool
    | T_Int, R_Int _
    | T_I64, R_I64
    | T_F64, R_F64 => ret (r, e)

    (* Widening casts *)
    | T_Int, R_I64 => ret (R_Int 64, e)

    (* Narrowing casts *)
    | T_I64, R_Int w =>
        if (w <=? 64)%positive
        then
            i <- emit_widen w 64 e ;;
            ret (R_I64, i)
        else
            i <- emit_op (OP_Conversion (CONV_Pure (Trunc false false)) (TYPE_I w) e i64) ;;
            back <- emit_widen 64 w i ;;
            ok <- emit_op (OP_ICmp false LLVMAst.Eq (TYPE_I w) back e) ;;
            emit_check ok inexact_code ;;
            ret (R_I64, i)

    (* Float <> int casts *)
    | T_F64, R_Int w =>
        if (w <=? 64)%positive
        then
            i <- emit_widen w 64 e ;;
            f <- emit_op (OP_Conversion (CONV_Pure Sitofp) i64 i double) ;;
            (* f can be 2^63, which is out of range *)
            in_range <- emit_op (OP_FCmp FOlt double f (f64_lit (f64_of_Z (2 ^ 63)))) ;;
            back <- emit_op (OP_Conversion (CONV_Pure Fptosi) double f i64) ;;
            same <- emit_op (OP_ICmp false LLVMAst.Eq i64 back i) ;;
            ok <- emit_select in_range same (EXP_Bool false) ;;
            emit_check ok inexact_code ;;
            ret (R_F64, f)
        else
            (* Vellvm's sitofp is wrong for these *)
            emit_error (EE_Unsupported "cast to F64 of an Int which may not fit in 64 bits")
    | T_I64, R_F64 =>
        in_range <- emit_f64_in_i64 e ;;
        '(i, same) <- emit_f64_to_i64 e ;;
        ok <- emit_select in_range same (EXP_Bool false) ;;
        emit_check ok inexact_code ;;
        ret (R_I64, i)
    | T_Int, R_F64 =>
        in_range <- emit_f64_in_i64 e ;;
        '(_, same) <- emit_f64_to_i64 e ;;
        (* every finite double outside of the i64 range is an integer *)
        gt <- emit_op (OP_FCmp FOgt double e (f64_lit (f64_inf true))) ;;
        lt <- emit_op (OP_FCmp FOlt double e (f64_lit (f64_inf false))) ;;
        finite <- emit_op (OP_IBinop And i1 gt lt) ;;
        ok <- emit_select in_range same finite ;;
        emit_check ok inexact_code ;;
        (* a finite double is less than 2^1024 *)
        i <- emit_op (OP_Conversion (CONV_Pure Fptosi) double e (TYPE_I 1025)) ;;
        ret (R_Int 1025, i)

    | T_Or _ _, _ | T_Top, _ | T_Bot, _ => emit_error (EE_Unsupported "cast to this type")
    | _, _ => emit_error (EE_IllTyped "operand of cast")
    end.

(* The instructions which evaluate t, and the representation and value of the result *)
Fixpoint emit_term (ctx : tlm_ctx) (t : Term) : Emit (Rep * exp typ) :=
    match t with
    (* void has no values, so this expression is never used *)
    | t_unit => ret (R_Unit, EXP_Undef)
    | t_bool b => ret (R_Bool, EXP_Bool b)
    | t_int z => ret (R_Int (int_width z), int_lit z)
    | t_i64 x => ret (R_I64, int_lit (Integers.signed x))
    | t_f64 f => ret (R_F64, f64_lit f)
    | t_bin_op op t1 t2 =>
        '(r1, e1) <- emit_term ctx t1 ;;
        '(r2, e2) <- emit_term ctx t2 ;;
        emit_bin_op op r1 e1 r2 e2
    | t_tlm_ident chan =>
        if (int_width chan <=? 64)%positive
        then
            match ctx chan with
            | Some ty =>
                match tlm_func ty with
                | Some (func, r) =>
                    v <- emit_instr (call (typ_of_rep r) func [(i64, int_lit chan)]) ;;
                    ret (r, v)
                | None => emit_error (EE_Unsupported "telemetry channel of this type")
                end
            | None => emit_error (EE_IllTyped "unknown telemetry channel")
            end
        else emit_error (EE_Unsupported "telemetry channel id which doesn't fit in an i64")
    | t_cast ty t' =>
        '(r, e) <- emit_term ctx t' ;;
        emit_cast ty r e
    end.


Definition declare (ret : typ) (name : string) (args : list typ) (attrs : list fn_attr) : declaration typ := {|
    dc_name := Name name;
    dc_type := TYPE_Function ret args false;
    dc_param_attrs := ([], map (fun _ => []) args);
    dc_attrs := attrs;
    dc_annotations := [];
    |}.

Definition define (ret : typ) (name : string) (args : list (typ * string)) (entry : block typ) (blocks : list (block typ))
    : definition typ (block typ * list (block typ)) := {|
    df_prototype := declare ret name (map fst args) [];
    df_args := map (fun arg => Name (snd arg)) args;
    df_instrs := (entry, blocks);
    |}.

Definition make_block (name : string) (c : code typ) (t : terminator typ) : block typ := {|
    blk_id := Name name;
    blk_phis := [];
    blk_code := c;
    blk_term := (IVoid 0, t, []);
    blk_comments := None;
    |}.

Definition check_func : definition typ (block typ * list (block typ)) :=
    define TYPE_Void "check" [(i1, "ok"); (TYPE_I 32, "code")]
        (make_block "entry" []
            (TERM_Br (i1, EXP_Ident (ID_Local (Name "ok"))) (Name "pass") (Name "fail")))
        [make_block "pass" [] TERM_Ret_void;
         make_block "fail"
            [(IVoid 0, call TYPE_Void "panic" [(TYPE_I 32, EXP_Ident (ID_Local (Name "code")))], [])]
            TERM_Unreachable].

Definition main_func (r : Rep) (c : code typ) (e : exp typ) : definition typ (block typ * list (block typ)) :=
    define (typ_of_rep r) "main" []
        (make_block "entry" c
            match r with
            | R_Unit => TERM_Ret_void
            | _ => TERM_Ret (typ_of_rep r, e)
            end)
        [].

Definition make_module (r : Rep) (c : code typ) (e : exp typ) : ll_toplevel_entities :=
    [TLE_Declaration (declare TYPE_Void "panic" [TYPE_I 32] [FNATTR_Noreturn]);
     TLE_Declaration (declare i1 "tlm_bool" [i64] []);
     TLE_Declaration (declare i64 "tlm_i64" [i64] []);
     TLE_Declaration (declare double "tlm_f64" [i64] []);
     TLE_Definition check_func;
     TLE_Definition (main_func r c e)].

(* A program whose @main evaluates t and returns its value *)
Definition emit_program (ctx : tlm_ctx) (t : Term) : EmitError + LLVMProgram :=
    match emit_term ctx t 0%Z with
    | inl err => inl err
    | inr ((r, e), c, _) => inr {| ret_rep := r; module := make_module r c e |}
    end.


(* If emit_program accepts a term, then the program does what the term does.
Proved in proof/EmitLLVMProof.v *)
Definition emit_program_correct : Prop := forall ctx t p,
    emit_program ctx t = inr p ->
    tree_rel ctx p (denote_term t) (denote_llvm p).

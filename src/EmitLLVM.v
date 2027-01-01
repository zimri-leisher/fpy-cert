(** The emitter: from an FpyE term to an LLVM program. What it means for the program to be
    correct is in [RelateFpyToLLVM]. *)

From Stdlib Require Import ZArith String List.
From ExtLib Require Import Structures.Monads.
From Flocq Require Import IEEE754.Binary.
From Vellvm Require Import Floats IEEE754_extra Syntax Semantics Params ParamsV IPtrInfinite Interfaces.Memory.
From FpyCert Require Import Syntax State SyntacticTyping.

Import ListNotations MonadNotation.
Local Open Scope string_scope.
Local Open Scope monad_scope.


(* Representation of Fpy values in LLVM *)

(* How the values of an Fpy type are represented in LLVM *)
Inductive Rep : Set :=
    | R_Unit
    | R_Bool
    | R_I64
    | R_U64
    | R_F64
    (* an LLVM struct with one field for each member, in the same order *)
    | R_Struct (members : list (Rep * name))
    (* an LLVM array with len elements *)
    | R_Array (elem : Rep) (len : nat)
    .

Lemma Rep_eq_dec : forall a b : Rep, {a = b} + {a <> b}.
Proof.
    fix IH 1. decide equality.
    - apply list_eq_dec. decide equality. apply string_dec.
    - apply Nat.eq_dec.
Defined.

Fixpoint typ_of_rep (r : Rep) : typ :=
    match r with
    | R_Unit => TYPE_Void
    | R_Bool => TYPE_I 1
    | R_I64 | R_U64 => TYPE_I 64
    | R_F64 => TYPE_FP FP_double
    | R_Struct ms => TYPE_Struct (map (fun m => typ_of_rep (fst m)) ms)
    | R_Array r' len => TYPE_Array (N.of_nat len) (typ_of_rep r')
    end.

(* LLVM's void has no values, so a unit can't be inside a struct or an array *)
Definition is_unit (r : Rep) : bool :=
    match r with
    | R_Unit => true
    | _ => false
    end.


(* The host interface. It is the one of Fpy's wasm host, which F Prime's WasmSequencer
implements: the functions are in the wasm module fprime_v1.

declare void @panic(i32 code)
    ends the program, never returns
declare i32 @tlm(i64 chan, ptr time, i32 time_size, ptr value, i32 value_size)
    reads a telemetry channel. Writes when the channel was last written, time_size bytes,
    to `time`, and F Prime's serialization of its value, at most value_size bytes, to
    `value`. Returns 0 if the channel has a value.

RelateFpyToLLVM says what a call to them is in Vellvm. *)

Definition tlm_not_found_code : Z := 3. (* TLM_CHAN_NOT_FOUND *)
Definition out_of_bounds_code : Z := 11. (* ARRAY_OUT_OF_BOUNDS *)
Definition overflow_code : Z := 12. (* ARITHMETIC_OVERFLOW *)
Definition invalid_bool_code : Z := 20. (* DESERIALIZE_ERROR_INVALID_BOOL *)
Definition inexact_code : Z := 21. (* Fpy doesn't have this one *)

(* The number of bytes of F Prime's serialization of a time *)
Definition time_size : Z := 11.

(* The number of bytes of F Prime's serialization of a value of type ty. Channels can't have
the other types. *)
Definition tlm_size (ty : Ty) : option Z :=
    match ty with
    | T_Bool => Some 1
    | T_I64 | T_U64 | T_F64 => Some 8
    | _ => None
    end%Z.


(* Programs *)

Record LLVMProgram := {
    (* @fpy_main returns a value with this representation *)
    ret_rep : Rep;
    module : ll_toplevel_entities;
    }.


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
Definition i32 : typ := TYPE_I 32.
Definition i8 : typ := TYPE_I 8.
Definition i1 : typ := TYPE_I 1.
Definition double : typ := TYPE_FP FP_double.
Definition pointer : typ := TYPE_Pointer None.

Definition int_lit (z : Z) : exp typ := EXP_Integer (Z.to_num_int z).
Definition f64_lit (f : float) : exp typ :=
    EXP_Float (FS_hex FH_X (N.to_hex_uint (Z.to_N (Integers.unsigned (Float.to_bits f))))).

Definition f64_of_Z (z : Z) : float := BofZ 53 1024 eq_refl eq_refl z.

(* Whether z is an i64 *)
Definition fits_i64 (z : Z) : bool := ((- 2 ^ 63 <=? z) && (z <? 2 ^ 63))%Z%bool.

Definition emit_add (r1 : Rep) (e1 : exp typ) (r2 : Rep) (e2 : exp typ) : Emit (Rep * exp typ) :=
    match r1, r2 with
    | R_I64, R_I64 =>
        (* no overflow iff the sum is less than e1 exactly when e2 is negative *)
        sum <- emit_op (OP_IBinop (LLVMAst.Add false false) i64 e1 e2) ;;
        less <- emit_op (OP_ICmp false Slt i64 sum e1) ;;
        neg <- emit_op (OP_ICmp false Slt i64 e2 (int_lit 0)) ;;
        ok <- emit_op (OP_ICmp false LLVMAst.Eq i1 less neg) ;;
        emit_check ok overflow_code ;;
        ret (R_I64, sum)
    | R_U64, R_U64 =>
        (* if it overflows, then the sum wraps to less than both operands *)
        sum <- emit_op (OP_IBinop (LLVMAst.Add false false) i64 e1 e2) ;;
        ok <- emit_op (OP_ICmp false Uge i64 sum e1) ;;
        emit_check ok overflow_code ;;
        ret (R_U64, sum)
    | R_F64, R_F64 =>
        sum <- emit_op (OP_FBinop FAdd [] double e1 e2) ;;
        ret (R_F64, sum)
    | _, _ => emit_error (EE_IllTyped "operands of +")
    end.

Definition emit_bin_op (op : BinOp) : Rep -> exp typ -> Rep -> exp typ -> Emit (Rep * exp typ) :=
    match op with
    | BinOp_Add => emit_add
    end.

(* `cond ? a : b`. Unlike `and`, this is not poison if cond is false and a is poison. *)
Definition emit_select (cond a b : exp typ) : Emit (exp typ) :=
    emit_op (OP_Select (i1, cond) (i1, a) (i1, b)).


(* Casts between integers and floats. LLVM's i64 has no sign: the instructions do. *)

Variant Sign := Signed | Unsigned.

Definition rep_of_int (s : Sign) : Rep :=
    match s with
    | Signed => R_I64
    | Unsigned => R_U64
    end.

(* The 64-bit integers with this sign are the ones from int_min up to, but not including, int_end *)
Definition int_min (s : Sign) : Z :=
    match s with
    | Signed => - 2 ^ 63
    | Unsigned => 0
    end.

Definition int_end (s : Sign) : Z :=
    match s with
    | Signed => 2 ^ 63
    | Unsigned => 2 ^ 64
    end.

Definition conv_f64_to_int (s : Sign) : pure_conversion :=
    match s with
    | Signed => Fptosi
    | Unsigned => Fptoui
    end.

Definition conv_int_to_f64 (s : Sign) : pure_conversion :=
    match s with
    | Signed => Sitofp
    | Unsigned => Uitofp false
    end.

(* Whether int_min <= f < int_end *)
Definition emit_f64_in_range (s : Sign) (f : exp typ) : Emit (exp typ) :=
    ge <- emit_op (OP_FCmp FOge double f (f64_lit (f64_of_Z (int_min s)))) ;;
    lt <- emit_op (OP_FCmp FOlt double f (f64_lit (f64_of_Z (int_end s)))) ;;
    emit_op (OP_IBinop And i1 ge lt).

(* f as an integer, and whether converting that back to a double gives f again.
If f is out of range, then both are poison. *)
Definition emit_f64_round_trip (s : Sign) (f : exp typ) : Emit (exp typ * exp typ) :=
    i <- emit_op (OP_Conversion (CONV_Pure (conv_f64_to_int s)) double f i64) ;;
    back <- emit_op (OP_Conversion (CONV_Pure (conv_int_to_f64 s)) i64 i double) ;;
    same <- emit_op (OP_FCmp FOeq double back f) ;;
    ret (i, same).

Definition emit_f64_to_int (s : Sign) (e : exp typ) : Emit (Rep * exp typ) :=
    in_range <- emit_f64_in_range s e ;;
    '(i, same) <- emit_f64_round_trip s e ;;
    ok <- emit_select in_range same (EXP_Bool false) ;;
    emit_check ok inexact_code ;;
    ret (rep_of_int s, i).

Definition emit_int_to_f64 (s : Sign) (e : exp typ) : Emit (Rep * exp typ) :=
    f <- emit_op (OP_Conversion (CONV_Pure (conv_int_to_f64 s)) i64 e double) ;;
    (* f can be int_end, which is out of range *)
    in_range <- emit_op (OP_FCmp FOlt double f (f64_lit (f64_of_Z (int_end s)))) ;;
    back <- emit_op (OP_Conversion (CONV_Pure (conv_f64_to_int s)) double f i64) ;;
    same <- emit_op (OP_ICmp false LLVMAst.Eq i64 back e) ;;
    ok <- emit_select in_range same (EXP_Bool false) ;;
    emit_check ok inexact_code ;;
    ret (R_F64, f).

(* A cast between I64 and U64, to the one with representation r. The values which both types
have are the ones whose highest bit is 0. *)
Definition emit_change_sign (r : Rep) (e : exp typ) : Emit (Rep * exp typ) :=
    ok <- emit_op (OP_ICmp false Sge i64 e (int_lit 0)) ;;
    emit_check ok inexact_code ;;
    ret (r, e).

Definition emit_cast (ty : Ty) (r : Rep) (e : exp typ) : Emit (Rep * exp typ) :=
    match ty, r with
    (* No-op casts *)
    | T_Unit, R_Unit
    | T_Bool, R_Bool
    | T_I64, R_I64
    | T_U64, R_U64
    | T_F64, R_F64 => ret (r, e)

    (* Signed <> unsigned casts *)
    | T_I64, R_U64 => emit_change_sign R_I64 e
    | T_U64, R_I64 => emit_change_sign R_U64 e

    (* Float <> int casts *)
    | T_F64, R_I64 => emit_int_to_f64 Signed e
    | T_F64, R_U64 => emit_int_to_f64 Unsigned e
    | T_I64, R_F64 => emit_f64_to_int Signed e
    | T_U64, R_F64 => emit_f64_to_int Unsigned e

    | T_Top, _ | T_Bot, _ => emit_error (EE_Unsupported "cast to this type")
    | _, _ => emit_error (EE_IllTyped "operand of cast")
    end.


(* Structs and arrays. They are LLVM values and not memory: `insertvalue` gives a copy of a
struct or an array with one position changed, and `extractvalue` gives what is at one
position. *)

(* agg with elems at the positions from k on *)
Fixpoint emit_inserts (t : typ) (agg : exp typ) (k : Z) (elems : list (typ * exp typ)) : Emit (exp typ) :=
    match elems with
    | [] => ret agg
    | elem :: elems' =>
        agg' <- emit_op (OP_InsertValue (t, agg) elem [Z.to_num_int k]) ;;
        emit_inserts t agg' (k + 1) elems'
    end.

(* The value of type t whose positions are elems. It starts as poison, and every position
is then written. *)
Definition emit_aggregate (t : typ) (elems : list (typ * exp typ)) : Emit (exp typ) :=
    emit_inserts t EXP_Poison 0 elems.

Definition emit_struct (members : list (Rep * exp typ * name)) : Emit (Rep * exp typ) :=
    if negb (no_dup_names (map snd members))
    then emit_error (EE_IllTyped "struct with two members of the same name")
    else if existsb (fun m => is_unit (fst (fst m))) members
    then emit_error (EE_Unsupported "unit member of a struct")
    else
        let r := R_Struct (map (fun m => (fst (fst m), snd m)) members) in
        match members with
        | [] => ret (r, EXP_Struct [])
        | _ =>
            v <- emit_aggregate (typ_of_rep r) (map (fun m => (typ_of_rep (fst (fst m)), snd (fst m))) members) ;;
            ret (r, v)
        end.

(* All the elements have the representation of the first *)
Definition emit_array (elems : list (Rep * exp typ)) : Emit (Rep * exp typ) :=
    match elems with
    | [] => emit_error (EE_IllTyped "array with no elements")
    | (r, _) :: _ =>
        if is_unit r
        then emit_error (EE_Unsupported "unit element of an array")
        else if forallb (fun elem => if Rep_eq_dec (fst elem) r then true else false) elems
        then
            let ra := R_Array r (length elems) in
            v <- emit_aggregate (typ_of_rep ra) (map (fun elem => (typ_of_rep r, snd elem)) elems) ;;
            ret (ra, v)
        else emit_error (EE_IllTyped "array elements of different types")
    end.

(* The position and representation of the first member called x. k is the position of the
first of ms. *)
Fixpoint find_member (ms : list (Rep * name)) (x : name) (k : Z) : option (Z * Rep) :=
    match ms with
    | [] => None
    | (r, nm) :: ms' => if String.eqb nm x then Some (k, r) else find_member ms' x (k + 1)
    end.

Definition emit_struct_elim (r : Rep) (e : exp typ) (x : name) : Emit (Rep * exp typ) :=
    match r with
    | R_Struct ms =>
        match find_member ms x 0 with
        | Some (k, r') =>
            v <- emit_op (OP_ExtractValue (typ_of_rep r, e) [Z.to_num_int k]) ;;
            ret (r', v)
        | None => emit_error (EE_IllTyped "struct without a member of this name")
        end
    | _ => emit_error (EE_IllTyped "member of a value which is not a struct")
    end.

(* The element of arr at position idx, which is from k up to k + n. `extractvalue` only
takes a position which is a constant, so this reads every element from k on and selects
the one at idx. *)
Fixpoint emit_select_elem (arr_t elem_t : typ) (arr idx : exp typ) (k : Z) (n : nat) : Emit (exp typ) :=
    here <- emit_op (OP_ExtractValue (arr_t, arr) [Z.to_num_int k]) ;;
    match n with
    | O => ret here
    | S n' =>
        later <- emit_select_elem arr_t elem_t arr idx (k + 1) n' ;;
        is_here <- emit_op (OP_ICmp false LLVMAst.Eq i64 idx (int_lit k)) ;;
        emit_op (OP_Select (i1, is_here) (elem_t, here) (elem_t, later))
    end.

Definition emit_array_elim (ra : Rep) (ea : exp typ) (ri : Rep) (ei : exp typ) : Emit (Rep * exp typ) :=
    match ra, ri with
    | R_Array r (S n), R_I64 =>
        let len := Z.of_nat (S n) in
        if fits_i64 len
        then
            (* an index below zero counts from the end *)
            neg <- emit_op (OP_ICmp false Slt i64 ei (int_lit 0)) ;;
            from_end <- emit_op (OP_IBinop (LLVMAst.Add false false) i64 ei (int_lit len)) ;;
            pos <- emit_op (OP_Select (i1, neg) (i64, from_end) (i64, ei)) ;;
            (* 0 <= pos < len, because a pos below zero is a large unsigned integer *)
            ok <- emit_op (OP_ICmp false Ult i64 pos (int_lit len)) ;;
            emit_check ok out_of_bounds_code ;;
            v <- emit_select_elem (typ_of_rep ra) (typ_of_rep r) ea pos 0 n ;;
            ret (r, v)
        else emit_error (EE_Unsupported "array with 2^63 or more elements")
    (* emit_array makes no such array *)
    | R_Array _ O, R_I64 => emit_error (EE_IllTyped "element of an array with no elements")
    | R_Array _ _, _ => emit_error (EE_IllTyped "index which is not an I64")
    | _, _ => emit_error (EE_IllTyped "element of a value which is not an array")
    end.

(* Telemetry. @fpy_main has two buffers for what @tlm writes: one for the time, which nothing
reads, and one for the value. *)

Definition tlm_time : exp typ := EXP_Ident (ID_Local (Name "tlm_time")).
Definition tlm_value : exp typ := EXP_Ident (ID_Local (Name "tlm_value")).

(* The n bytes of the value buffer from position `off` on *)
Fixpoint emit_load_bytes (off : Z) (n : nat) : Emit (list (exp typ)) :=
    match n with
    | O => ret []
    | S n' =>
        p <- emit_op (OP_GetElementPtr i8 (pointer, tlm_value) [(i64, int_lit off)]) ;;
        byte <- emit_instr (INSTR_Load i8 (pointer, p) []) ;;
        rest <- emit_load_bytes (off + 1) n' ;;
        ret (byte :: rest)
    end.

(* The bytes of the value of a channel, which are `size` bytes. Panics if the channel has
no value. *)
Definition emit_tlm_read (chan size : Z) : Emit (list (exp typ)) :=
    valid <- emit_instr (call i32 "tlm"
        [(i64, int_lit chan); (pointer, tlm_time); (i32, int_lit time_size); (pointer, tlm_value); (i32, int_lit size)]) ;;
    found <- emit_op (OP_ICmp false LLVMAst.Eq i32 valid (int_lit 0)) ;;
    emit_check found tlm_not_found_code ;;
    emit_load_bytes 0 (Z.to_nat size).

(* The integer whose bytes are those of acc and then `bytes`, highest first:
acc * 256 + byte for each of them *)
Fixpoint emit_big_endian (acc : exp typ) (bytes : list (exp typ)) : Emit (exp typ) :=
    match bytes with
    | [] => ret acc
    | byte :: bytes' =>
        low <- emit_op (OP_Conversion (CONV_Pure (Zext false)) i8 byte i64) ;;
        high <- emit_op (OP_IBinop (LLVMAst.Mul false false) i64 acc (int_lit 256)) ;;
        acc' <- emit_op (OP_IBinop (LLVMAst.Add false false) i64 high low) ;;
        emit_big_endian acc' bytes'
    end.

(* The value of type ty whose F Prime serialization is `bytes` *)
Definition emit_deserialize (ty : Ty) (bytes : list (exp typ)) : Emit (Rep * exp typ) :=
    match ty, bytes with
    (* true is 0xFF and false is 0x00. Any other byte is a panic, as in Fpy. *)
    | T_Bool, [byte] =>
        is_true <- emit_op (OP_ICmp false LLVMAst.Eq i8 byte (int_lit 255)) ;;
        is_false <- emit_op (OP_ICmp false LLVMAst.Eq i8 byte (int_lit 0)) ;;
        ok <- emit_op (OP_IBinop (Or false) i1 is_true is_false) ;;
        emit_check ok invalid_bool_code ;;
        ret (R_Bool, is_true)
    | T_I64, _ =>
        v <- emit_big_endian (int_lit 0) bytes ;;
        ret (R_I64, v)
    | T_U64, _ =>
        v <- emit_big_endian (int_lit 0) bytes ;;
        ret (R_U64, v)
    (* the bits of the double, as an integer *)
    | T_F64, _ =>
        bits <- emit_big_endian (int_lit 0) bytes ;;
        v <- emit_op (OP_Conversion CONV_Bitcast i64 bits double) ;;
        ret (R_F64, v)
    | _, _ => emit_error (EE_Unsupported "telemetry channel of this type")
    end.


(* The members of a struct, in order. emit is a parameter outside of the fix so that the
termination checker accepts passing emit_term to it. *)
Definition emit_members (emit : Term -> Emit (Rep * exp typ))
    : list (Term * name) -> Emit (list (Rep * exp typ * name)) :=
    fix go ms :=
        match ms with
        | [] => ret []
        | (tm, nm) :: ms' =>
            '(r, e) <- emit tm ;;
            rest <- go ms' ;;
            ret ((r, e, nm) :: rest)
        end.

(* The elements of an array, in order *)
Definition emit_elems (emit : Term -> Emit (Rep * exp typ))
    : list Term -> Emit (list (Rep * exp typ)) :=
    fix go es :=
        match es with
        | [] => ret []
        | tm :: es' =>
            re <- emit tm ;;
            rest <- go es' ;;
            ret (re :: rest)
        end.

(* The instructions which evaluate t, and the representation and value of the result *)
Fixpoint emit_term (ctx : tlm_ctx) (t : Term) : Emit (Rep * exp typ) :=
    match t with
    (* void has no values, so this expression is never used *)
    | t_unit => ret (R_Unit, EXP_Undef)
    | t_bool b => ret (R_Bool, EXP_Bool b)
    | t_i64 x => ret (R_I64, int_lit (Integers.signed x))
    | t_u64 x => ret (R_U64, int_lit (Integers.unsigned x))
    | t_f64 f => ret (R_F64, f64_lit f)
    | t_bin_op op t1 t2 =>
        '(r1, e1) <- emit_term ctx t1 ;;
        '(r2, e2) <- emit_term ctx t2 ;;
        emit_bin_op op r1 e1 r2 e2
    | t_tlm_ident chan =>
        if fits_i64 chan
        then
            match ctx chan with
            | Some ty =>
                match tlm_size ty with
                | Some size =>
                    bytes <- emit_tlm_read chan size ;;
                    emit_deserialize ty bytes
                | None => emit_error (EE_Unsupported "telemetry channel of this type")
                end
            | None => emit_error (EE_IllTyped "unknown telemetry channel")
            end
        else emit_error (EE_Unsupported "telemetry channel id which doesn't fit in an i64")
    | t_cast ty t' =>
        '(r, e) <- emit_term ctx t' ;;
        emit_cast ty r e
    | t_struct ms =>
        members <- emit_members (emit_term ctx) ms ;;
        emit_struct members
    | t_array es =>
        elems <- emit_elems (emit_term ctx) es ;;
        emit_array elems
    | t_struct_elim t' x =>
        '(r, e) <- emit_term ctx t' ;;
        emit_struct_elim r e x
    | t_array_elim a idx =>
        '(ra, ea) <- emit_term ctx a ;;
        '(ri, ei) <- emit_term ctx idx ;;
        emit_array_elim ra ea ri ei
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

(* The size of the largest value of the telemetry channels which t reads *)
Fixpoint max_tlm_size (ctx : tlm_ctx) (t : Term) : Z :=
    match t with
    | t_unit | t_bool _ | t_f64 _ | t_i64 _ | t_u64 _ => 0
    | t_bin_op _ t1 t2 => Z.max (max_tlm_size ctx t1) (max_tlm_size ctx t2)
    | t_tlm_ident chan =>
        match ctx chan with
        | Some ty =>
            match tlm_size ty with
            | Some size => size
            | None => 0
            end
        | None => 0
        end
    | t_cast _ t' => max_tlm_size ctx t'
    | t_struct ms => fold_right (fun m size => Z.max (max_tlm_size ctx (fst m)) size) 0 ms
    | t_array es => fold_right (fun e size => Z.max (max_tlm_size ctx e) size) 0 es
    | t_struct_elim t' _ => max_tlm_size ctx t'
    | t_array_elim a idx => Z.max (max_tlm_size ctx a) (max_tlm_size ctx idx)
    end%Z.

Definition alloca_bytes (name : string) (size : Z) : instr_id * instr typ * list (metadata typ) :=
    (IId (Name name), INSTR_Alloca i8 [ANN_num_elements (i64, int_lit size)], []).

(* Evaluates the term: c are the instructions and e is the value. value_size is the size of
the buffer for the values of telemetry channels. *)
Definition main_func (value_size : Z) (r : Rep) (c : code typ) (e : exp typ)
    : definition typ (block typ * list (block typ)) :=
    define (typ_of_rep r) "fpy_main" []
        (make_block "entry"
            (alloca_bytes "tlm_time" time_size :: alloca_bytes "tlm_value" value_size :: c)
            match r with
            | R_Unit => TERM_Ret_void
            | _ => TERM_Ret (typ_of_rep r, e)
            end)
        [].

(* What the host calls to run the program: the host has no use for the value *)
Definition entry_func (r : Rep) : definition typ (block typ * list (block typ)) :=
    define TYPE_Void "main" []
        (make_block "entry" [(IVoid 0, call (typ_of_rep r) "fpy_main" [], [])] TERM_Ret_void)
        [].

(* How wasm finds a function of the host *)
Definition host_import (name : string) : list fn_attr :=
    [FNATTR_Key_value ("wasm-import-module", "fprime_v1"); FNATTR_Key_value ("wasm-import-name", name)].

Definition make_module (value_size : Z) (r : Rep) (c : code typ) (e : exp typ) : ll_toplevel_entities :=
    [TLE_Declaration (declare TYPE_Void "panic" [i32] (FNATTR_Noreturn :: host_import "panic"));
     TLE_Declaration (declare i32 "tlm" [i64; pointer; i32; pointer; i32] (host_import "tlm"));
     TLE_Definition check_func;
     TLE_Definition (main_func value_size r c e);
     TLE_Definition (entry_func r)].

(* A program whose @fpy_main evaluates t and returns its value *)
Definition emit_program (ctx : tlm_ctx) (t : Term) : EmitError + LLVMProgram :=
    match emit_term ctx t 0%Z with
    | inl err => inl err
    | inr ((r, e), c, _) => inr {| ret_rep := r; module := make_module (max_tlm_size ctx t) r c e |}
    end.

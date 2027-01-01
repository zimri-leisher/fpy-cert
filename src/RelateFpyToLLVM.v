(** What it means for an LLVM program to do what an FpyE term does: which LLVM values
    represent Fpy values, which LLVM events correspond to Fpy events, and the statements
    that [emit_program] is correct and which terms it accepts. The proofs are in proof/. *)

From Stdlib Require Import ZArith String List.
From ExtLib Require Import Structures.Maps.
From Flocq Require Import IEEE754.Binary.
From ITree Require Import ITree Basics.HeterogeneousRelations Eq.Eqit Eq.Rutt.
From Vellvm Require Import Floats IEEE754_extra Syntax Semantics Params ParamsV IPtrInfinite Interfaces.Memory.
From Vellvm Require Import Utils.ListUtil Utils.IntMaps Implementations.Memory Semantics.Libraries.
From FpyCert Require Import Syntax State SyntacticTyping Denote EmitLLVM.

Import ListNotations ITreeNotations.
Local Open Scope string_scope.
Local Open Scope itree_scope.

#[local] Instance Pa : Params := @ParamsV IPZ IPZTheory.


(* Values *)

Fixpoint dtyp_of_rep (r : Rep) : dtyp :=
    match r with
    | R_Unit => DTYPE_Void
    | R_Bool => DTYPE_I 1
    | R_I64 | R_U64 => DTYPE_I 64
    | R_F64 => DTYPE_FP FP_double
    | R_Struct ms => DTYPE_Struct false (map (fun m => dtyp_of_rep (fst m)) ms)
    | R_Array r' len => DTYPE_Array false (N.of_nat len) (dtyp_of_rep r')
    end.

(* Fpy and Vellvm disagree on which NaN an addition returns, and neither language can
tell NaNs apart *)
Definition same_f64 (f f' : float) : Prop :=
    f = f' \/ (is_nan _ _ f = true /\ is_nan _ _ f' = true).

(* `value_rel r v d`: d is the LLVM value which represents v *)
Inductive value_rel : Rep -> Value -> dvalue -> Prop :=
    | VR_Unit :
        value_rel R_Unit v_unit (DVALUE_Base DVALUE_None)
    | VR_Bool :
        forall b, value_rel R_Bool (v_bool b) (DVALUE_Base (DVALUE_I 1 (if b then Integers.one else Integers.zero)))
    | VR_I64 :
        forall x, value_rel R_I64 (v_i64 x) (DVALUE_Base (DVALUE_I 64 x))
    | VR_U64 :
        forall x, value_rel R_U64 (v_u64 x) (DVALUE_Base (DVALUE_I 64 x))
    | VR_F64 :
        forall f f', same_f64 f f' -> value_rel R_F64 (v_f64 f) (DVALUE_Base (DVALUE_Double f'))
    | VR_Struct :
        forall rs vs ds,
        members_rel rs vs ds ->
        value_rel (R_Struct rs) (struct_of_values vs) (DVALUE_Struct false ds)
    | VR_Array :
        forall r vs ds,
        Forall2 (value_rel r) vs ds ->
        value_rel (R_Array r (length vs)) (array_of_values vs) (DVALUE_Array false ds)

(* `members_rel rs vs ds`: the members vs of a struct have the names and representations
rs, in the same order, and ds are the LLVM values which represent them *)
with members_rel : list (Rep * name) -> list (Value * name) -> list dvalue -> Prop :=
    | MR_Nil :
        members_rel [] [] []
    | MR_Cons :
        forall r v d x rs vs ds,
        value_rel r v d ->
        members_rel rs vs ds ->
        members_rel ((r, x) :: rs) ((v, x) :: vs) (d :: ds)
    .


(* The host *)

(* The host's functions, as Vellvm runs them. A call is a HostCall event with the name of the
function, and the host answers the event. *)

(* Nothing is said about the answer: the host doesn't return from @panic *)
Definition host_panic : function_denotation :=
    fun args => answer <- trigger (HostCall "panic" args) ;; Ret (inr answer).

(* Writes bytes to memory, from address p on *)
Fixpoint store_bytes (p : ptr) (bytes : list dvalue) : CFGtop unit :=
    match bytes with
    | [] => Ret tt
    | byte :: bytes' =>
        store (DTYPE_I 8) (DVALUE_Base (DVALUE_Pointer p)) byte ;;
        p' <- EOU_to_itree (ptr_byte_offset p 1%Z) ;;
        store_bytes p' bytes'
    end.

(* What @tlm does with the host's answer, which is what @tlm returns and the bytes for each
buffer: it writes the bytes *)
Definition write_tlm_answer (time value : ptr) (answer : dvalue) : CFGtop (exc + dvalue) :=
    match answer with
    | DVALUE_Struct false [valid; DVALUE_Array false time_bytes; DVALUE_Array false value_bytes] =>
        store_bytes time time_bytes ;;
        store_bytes value value_bytes ;;
        Ret (inr valid)
    | _ => raise "@tlm: answer"
    end.

(* The event has the channel and the sizes of the two buffers *)
Definition host_tlm : function_denotation :=
    fun args =>
        match args with
        | [chan; DVALUE_Base (DVALUE_Pointer time); time_size; DVALUE_Base (DVALUE_Pointer value); value_size] =>
            answer <- trigger (HostCall "tlm" [chan; time_size; value_size]) ;;
            write_tlm_answer time value answer
        | _ => raise "@tlm: arguments"
        end.

(* The functions of the host which a program declares. EmitLLVM says what they do. *)
Definition host_funcs : list (function_id * function_denotation) :=
    [(Name "panic", host_panic); (Name "tlm", host_tlm)].


(* F Prime's serialization *)

(* The 8 bytes of x, highest first *)
Definition big_endian (x : Z) : list (@Integers.bit_int 8) :=
    map (fun k => Integers.repr (x / 2 ^ (8 * k))) [7; 6; 5; 4; 3; 2; 1; 0]%Z.

(* `serializes ty v bytes`: bytes are F Prime's serialization of v, which has type ty *)
Variant serializes : Ty -> Value -> list (@Integers.bit_int 8) -> Prop :=
    | S_Bool :
        forall b, serializes T_Bool (v_bool b) [Integers.repr (if b then 255 else 0)]
    | S_I64 :
        forall x, serializes T_I64 (v_i64 x) (big_endian (Integers.unsigned x))
    | S_U64 :
        forall x, serializes T_U64 (v_u64 x) (big_endian (Integers.unsigned x))
    (* a double is serialized as its bits *)
    | S_F64 :
        forall f, serializes T_F64 (v_f64 f) (big_endian (Integers.unsigned (Float.to_bits f)))
    .


(* Running a program *)

(* The initial state of Vellvm's interpreter *)
Definition init_state : FusedS :=
    (initial_state, ((Build_stack_frame Maps.empty None None, []), Maps.empty)).

(* Vellvm's [denote_vellvm], with `hosts` next to Vellvm's own library functions. A library
function is one which the module declares and whose behavior is written in Rocq, like puts.
A call to any other declared function is an event with the function's address. *)
Definition denote_module (hosts : list (function_id * function_denotation))
    (ret : dtyp) (entry : function_id) (args : list dvalue) (m : CFG.mcfg dtyp) : MCFGtop dvalue :=
    build_global_environment m ;;
    defns <- map_monad address_one_function (m_definitions m) ;;
    libraries <- map_monad address_one_library_function (hosts ++ library_functions (m_declarations m)) ;;
    addr <- gread entry ;;
    rv <- denote_mcfg (IP.of_list (defns ++ libraries)) ret addr args ;;
    match rv with
    | inl exc => raiseLLVM exc
    | inr rv => Ret rv
    end.

(* The behavior of calling @fpy_main *)
Definition denote_llvm (p : LLVMProgram) : MCFGbot (Res dvalue) :=
    interp_mcfg
        (denote_module host_funcs (dtyp_of_rep (ret_rep p)) (Name "fpy_main") []
            (convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS (module p)))))
        init_state.


(* Relation between Fpy and LLVM behavior *)

Definition dv_i (w : positive) (z : Z) : dvalue := DVALUE_Base (DVALUE_I w (Integers.repr z)).

Definition dv_byte (b : @Integers.bit_int 8) : dvalue := DVALUE_Base (DVALUE_I 8 b).

(* A call to the host's @panic *)
Definition panic_call (code : Z) : MCFGEbot dvalue :=
    inl1 (HostCall "panic" [dv_i 32 code]).

(* A call to the host's @tlm, with a buffer of `size` bytes for the value *)
Definition tlm_call (chan : @Integers.bit_int 64) (size : Z) : MCFGEbot dvalue :=
    inl1 (HostCall "tlm" [DVALUE_Base (DVALUE_I 64 chan); dv_i 32 time_size; dv_i 32 size]).

(* An answer to it: what @tlm returns, and the bytes of the time and of the value *)
Definition tlm_answer (valid : Z) (time value : list (@Integers.bit_int 8)) : dvalue :=
    DVALUE_Struct false [dv_i 32 valid; DVALUE_Array false (map dv_byte time); DVALUE_Array false (map dv_byte value)].

(* Which LLVM event each Fpy event becomes: always a call to one of the host's functions.
There is no case for IllFormedE, so a tree with a type error is not related to any program.
There is also no case for LLVM's UB, OOM, exception and failure events, or for a call to
a function which is not the host's, so a program related to an Fpy tree never raises them. *)
Variant event_rel (ctx : tlm_ctx) : prerel AllE MCFGEbot :=
    | ER_Overflow :
        event_rel ctx void dvalue (inl1 (inl1 Overflow)) (panic_call overflow_code)
    | ER_Inexact :
        event_rel ctx void dvalue (inl1 (inl1 Inexact)) (panic_call inexact_code)
    | ER_OutOfBounds :
        event_rel ctx void dvalue (inl1 (inl1 OutOfBounds)) (panic_call out_of_bounds_code)
    | ER_GetTlm :
        forall chan ty size,
        ctx (Integers.signed chan) = Some ty ->
        tlm_size ty = Some size ->
        event_rel ctx Value dvalue (inr1 (GetTlm (Integers.signed chan))) (tlm_call chan size)
    .

(* What we assume about the host: it answers a telemetry read with 0 (the channel has a
value), a time, and F Prime's serialization of a value of the channel's type. There is no
case for panics, so nothing is assumed (or proved) about what happens if @panic returns. *)
Variant answer_rel (ctx : tlm_ctx) : postrel AllE MCFGEbot :=
    | AR_GetTlm :
        forall z ty v call time bytes,
        ctx z = Some ty ->
        Z.of_nat (length time) = time_size ->
        serializes ty v bytes ->
        answer_rel ctx Value dvalue (inr1 (GetTlm z)) v (inl1 call) (tlm_answer 0 time bytes)
    .

Definition result_rel (p : LLVMProgram) (v : Value) (r : Res dvalue) : Prop :=
    value_rel (ret_rep p) v (snd r).

(* rutt is eutt for trees which have different event types *)
Definition tree_rel (ctx : tlm_ctx) (p : LLVMProgram) : UnhandledTree -> MCFGbot (Res dvalue) -> Prop :=
    rutt (event_rel ctx) (answer_rel ctx) (result_rel p).


(* If emit_program accepts a term, then the program does what the term does.
Proved in proof/EmitLLVMProof.v *)
Definition emit_program_correct : Prop := forall ctx t p,
    emit_program ctx t = inr p ->
    tree_rel ctx p (denote_term t) (denote_llvm p).


(* Which terms emit_program accepts *)

(* The representation of the values of type ty. No supported term has type T_Top or T_Bot,
so what this gives for them is never used. *)
Fixpoint rep_of_ty (ty : Ty) : Rep :=
    match ty with
    | T_Unit => R_Unit
    | T_Bool => R_Bool
    | T_F64 => R_F64
    | T_I64 => R_I64
    | T_U64 => R_U64
    | T_Top | T_Bot => R_Unit
    | T_Struct fs => R_Struct (map (fun f => (rep_of_ty (fst f), snd f)) fs)
    | T_Array (el, len) => R_Array (rep_of_ty el) len
    end.

Definition is_unit_typed (ctx : tlm_ctx) (t : Term) : bool :=
    match type_of ctx t with
    | Some T_Unit => true
    | _ => false
    end.

(* Whether t is without the things which the emitter rejects in a well-typed term. Each of
them has a comment here. *)
Fixpoint supported (ctx : tlm_ctx) (t : Term) : bool :=
    match t with
    | t_unit | t_bool _ | t_f64 _ | t_i64 _ | t_u64 _ => true
    | t_bin_op _ t1 t2 => supported ctx t1 && supported ctx t2
    (* a channel whose id is not an i64, or whose type the emitter can't deserialize *)
    | t_tlm_ident chan =>
        fits_i64 chan &&
        match ctx chan with
        | Some ty =>
            match tlm_size ty with
            | Some _ => true
            | None => false
            end
        (* a type error *)
        | None => true
        end
    | t_cast _ t' => supported ctx t'
    (* a unit inside a struct or an array: LLVM's void has no values *)
    | t_struct ms => forallb (fun m => supported ctx (fst m) && negb (is_unit_typed ctx (fst m))) ms
    | t_array es => forallb (fun e => supported ctx e && negb (is_unit_typed ctx e)) es
    | t_struct_elim t' _ => supported ctx t'
    (* an element of an array with 2^63 or more elements: the bounds check has the length
    as an i64 *)
    | t_array_elim a idx =>
        supported ctx a && supported ctx idx &&
        match type_of ctx a with
        | Some (T_Array (_, len)) => (Z.of_nat len <? 2 ^ 63)%Z
        | _ => true
        end
    end%bool.

(* emit_program accepts every well-typed term which is [supported]. So it only fails for a
type error, or for one of the things which [supported] lists.
Proved in proof/EmitComplete.v *)
Definition emit_program_complete : Prop := forall ctx t ty,
    syn_typed ctx t ty ->
    supported ctx t = true ->
    exists p, emit_program ctx t = inr p /\ ret_rep p = rep_of_ty ty.

(* The other direction: emit_program only accepts a well-typed term which is [supported].
So the terms which it accepts are exactly those.
Proved in proof/EmitSound.v *)
Definition emit_program_sound : Prop := forall ctx t p,
    emit_program ctx t = inr p ->
    exists ty, syn_typed ctx t ty /\ supported ctx t = true /\ ret_rep p = rep_of_ty ty.

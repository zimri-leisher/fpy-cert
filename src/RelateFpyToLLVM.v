(** What it means for an LLVM program to do what an FpyE term does: which LLVM values
    represent Fpy values, which LLVM events correspond to Fpy events, and the statement
    that [emit_program] is correct. The proofs are in proof/. *)

From Stdlib Require Import ZArith String List.
From ExtLib Require Import Structures.Maps.
From Flocq Require Import IEEE754.Binary.
From ITree Require Import ITree Basics.HeterogeneousRelations Eq.Eqit Eq.Rutt.
From Vellvm Require Import Floats IEEE754_extra Syntax Semantics Params ParamsV IPtrInfinite Interfaces.Memory.
From FpyCert Require Import Syntax State Denote EmitLLVM.

Import ListNotations.
Local Open Scope string_scope.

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


(* Running a program *)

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
    | ER_OutOfBounds :
        forall f,
        func_addr p "panic" f ->
        event_rel ctx p void dvalue (inl1 (inl1 OutOfBounds)) (inl1 (ExternalCall DTYPE_Void f [dv_i 32 out_of_bounds_code]))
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


(* If emit_program accepts a term, then the program does what the term does.
Proved in proof/EmitLLVMProof.v *)
Definition emit_program_correct : Prop := forall ctx t p,
    emit_program ctx t = inr p ->
    tree_rel ctx p (denote_term t) (denote_llvm p).

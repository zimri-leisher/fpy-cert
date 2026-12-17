From Stdlib Require Import ZArith String.
From FpyCert Require Import Syntax State.
From ITree Require Import ITree Events.State.
From Vellvm Require Import Floats Integers IEEE754_extra.
Import ITree.Basics.Basics.Monads.

Import ITreeNotations.
Local Open Scope itree_scope.
Local Open Scope Z_scope.
Local Open Scope string_scope.

Variant PanicE : Type -> Type :=
    | Overflow : PanicE void
    | Inexact : PanicE void
    | TlmNotFound : Z -> PanicE void
    .

Variant HostE : Type -> Type :=
    | GetTlm : Z -> HostE Value
    .

Variant IllFormedE : Type -> Type :=
    | TypeError : string -> IllFormedE void
    .

Definition AllE := (PanicE +' IllFormedE) +' HostE.

Definition RuntimeE := PanicE +' IllFormedE.

Definition UnhandledTree : Type := itree AllE Value.

Definition RuntimeTree : Type := itree RuntimeE (tlm_env * Value).

Variant OpResult :=
    | OpOk (v : Value)
    | OpOverflow
    | OpIllTyped
    | OpInexact
    .

Definition eval_bin_op (op : BinOp) (v1 v2 : Value) : OpResult :=
    match op, val_term v1, val_term v2 with
    | BinOp_Add, t_int z1, t_int z2 => 
        OpOk (v_int (z1 + z2))
    | BinOp_Add, t_i64 z1, t_i64 z2 => 
        (* third arg is carry bit, don't need it *)
        if eq (add_overflow z1 z2 zero) zero
        then OpOk (v_i64 (add z1 z2))
        else OpOverflow
    | BinOp_Add, t_f64 f1, t_f64 f2 =>
        OpOk (v_f64 (Float.add f1 f2))
    | _, _, _ => OpIllTyped
    end.

Definition denote_op_result (op_result : OpResult) : UnhandledTree :=
    match op_result with
    | OpOk v => Ret v
    | OpOverflow => x <- trigger Overflow ;; match x : void with end
    | OpIllTyped => x <- trigger (TypeError "ill typed") ;; match x : void with end
    | OpInexact => x <- trigger Inexact ;; match x : void with end
    end.

Definition denote_bin_op (op : BinOp) (v1 v2 : Value) : UnhandledTree :=
    denote_op_result (eval_bin_op op v1 v2).

Definition int_to_i64 (z : Z) : option (@bit_int 64) :=
    let i := @repr 64 z in
    if (signed i =? z)%Z then Some i else None.

Definition int_to_f64 (z : Z) : option float :=
    let f := BofZ 53 1024 eq_refl eq_refl z in
    match ZofB 53 1024 f with
    | Some z' => if (z' =? z)%Z then Some f else None
    | None => None
    end.

Definition f64_to_int (f : float) : option Z :=
    match ZofB 53 1024 f with
    | Some z => if Float.cmp Ceq f (BofZ 53 1024 eq_refl eq_refl z) then Some z else None
    | None => None
    end.

Definition eval_cast (ty : Ty) (operand : Value) : OpResult :=
    match ty, val_term operand with
    (* No-op casts*)
    | T_F64, t_f64 f => OpOk (v_f64 f)
    | T_I64, t_i64 i => OpOk (v_i64 i)
    | T_Int, t_int i => OpOk (v_int i)
    | T_Bool, t_bool b => OpOk (v_bool b)
    | T_Unit, t_unit => OpOk (v_unit)

    (* Widening casts *)
    | T_Int, t_i64 i => OpOk (v_int (signed i))

    (* Narrowing casts *)
    | T_I64, t_int z =>
        match int_to_i64 z with
        | Some i => OpOk (v_i64 i)
        | None => OpInexact
        end

    (* Float <> int casts*)
    | T_F64, t_int i =>
        match int_to_f64 i with
        | Some f => OpOk (v_f64 f)
        | None => OpInexact
        end
    | T_Int, t_f64 f =>
        match f64_to_int f with
        | Some z => OpOk (v_int z)
        | None => OpInexact
        end
    | T_I64, t_f64 f =>
        match f64_to_int f with
        | Some z => 
            match int_to_i64 z with
            | Some i => OpOk (v_i64 i)
            | None => OpInexact
            end
        | None => OpInexact
        end
    
    | _, _ => OpIllTyped

    end.


(* I'd like to say that, for any real, putting it into a value,
casting that value without error, and pulling it out again will give the same real*)


Definition denote_cast (ty : Ty) (operand : Value) : UnhandledTree :=
    denote_op_result (eval_cast ty operand).

Fixpoint denote_term (o : Term) : UnhandledTree :=
    match o with
    | t_unit => Ret (v_unit : Value)
    | t_bool b => Ret (v_bool b : Value)
    | t_int z => Ret (v_int z : Value)
    | t_f64 f => Ret (v_f64 f : Value)
    | t_i64 x => Ret (v_i64 x : Value)
    | t_bin_op op t1 t2 =>
        lhs <- denote_term t1 ;;
        rhs <- denote_term t2 ;;
        denote_bin_op op lhs rhs
    | t_tlm_ident i =>
        trigger (GetTlm i)
    | t_cast ty tm =>
        operand <- denote_term tm ;;
        denote_cast ty operand
    end.


Definition handler_host : HostE ~> stateT tlm_env (itree RuntimeE) :=
    fun _ e env =>
        match e with
        | GetTlm z =>
            match env z with
            | Some v => Ret (env, v)
            | None => vis (TlmNotFound z) (fun x : void => match x with end)
            end
        end.


Definition handler_base : AllE ~> stateT tlm_env (itree RuntimeE) :=
    case_ pure_state handler_host.

Definition handle_base_events (t : UnhandledTree) (env : tlm_env) : RuntimeTree :=
    interp_state handler_base t env.


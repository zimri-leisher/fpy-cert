From Stdlib Require Import ZArith String List.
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
    | OutOfBounds : PanicE void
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

Variant EvalResult :=
    | EvalOk (v : Value)
    | EvalOverflow
    | EvalIllTyped
    | EvalInexact
    | EvalOutOfBounds
    .

Definition eval_bin_op (op : BinOp) (v1 v2 : Value) : EvalResult :=
    match op, val_term v1, val_term v2 with
    | BinOp_Add, t_i64 z1, t_i64 z2 => 
        (* third arg is carry bit, don't need it *)
        if eq (add_overflow z1 z2 zero) zero
        then EvalOk (v_i64 (add z1 z2))
        else EvalOverflow
    | BinOp_Add, t_u64 z1, t_u64 z2 =>
        if eq (add_carry z1 z2 zero) zero
        then EvalOk (v_u64 (add z1 z2))
        else EvalOverflow
    | BinOp_Add, t_f64 f1, t_f64 f2 =>
        EvalOk (v_f64 (Float.add f1 f2))
    | _, _, _ => EvalIllTyped
    end.

Definition denote_eval_result (eval_result : EvalResult) : UnhandledTree :=
    match eval_result with
    | EvalOk v => Ret v
    | EvalOverflow => x <- trigger Overflow ;; match x : void with end
    | EvalIllTyped => x <- trigger (TypeError "ill typed") ;; match x : void with end
    | EvalInexact => x <- trigger Inexact ;; match x : void with end
    | EvalOutOfBounds => x <- trigger OutOfBounds ;; match x : void with end
    end.

Definition denote_bin_op (op : BinOp) (v1 v2 : Value) : UnhandledTree :=
    denote_eval_result (eval_bin_op op v1 v2).

Definition int_to_i64 (z : Z) : option (@bit_int 64) :=
    let i := @repr 64 z in
    if (signed i =? z)%Z then Some i else None.

Definition int_to_u64 (z : Z) : option (@bit_int 64) :=
    let i := @repr 64 z in
    if (unsigned i =? z)%Z then Some i else None.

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

Definition eval_cast (ty : Ty) (operand : Value) : EvalResult :=
    match ty, val_term operand with
    (* No-op casts*)
    | T_F64, t_f64 f => EvalOk (v_f64 f)
    | T_I64, t_i64 i => EvalOk (v_i64 i)
    | T_U64, t_u64 i => EvalOk (v_u64 i)
    | T_Bool, t_bool b => EvalOk (v_bool b)
    | T_Unit, t_unit => EvalOk (v_unit)

    (* Signed <> unsigned casts *)
    | T_I64, t_u64 i =>
        match int_to_i64 (unsigned i) with
        | Some i' => EvalOk (v_i64 i')
        | None => EvalInexact
        end
    | T_U64, t_i64 i =>
        match int_to_u64 (signed i) with
        | Some i' => EvalOk (v_u64 i')
        | None => EvalInexact
        end

    (* Float <> int casts*)
    | T_F64, t_i64 i =>
        match int_to_f64 (signed i) with
        | Some f => EvalOk (v_f64 f)
        | None => EvalInexact
        end
    | T_F64, t_u64 i =>
        match int_to_f64 (unsigned i) with
        | Some f => EvalOk (v_f64 f)
        | None => EvalInexact
        end
    | T_I64, t_f64 f =>
        match f64_to_int f with
        | Some z => 
            match int_to_i64 z with
            | Some i => EvalOk (v_i64 i)
            | None => EvalInexact
            end
        | None => EvalInexact
        end
    | T_U64, t_f64 f =>
        match f64_to_int f with
        | Some z => 
            match int_to_u64 z with
            | Some i => EvalOk (v_u64 i)
            | None => EvalInexact
            end
        | None => EvalInexact
        end
    
    | _, _ => EvalIllTyped

    end.


(* I'd like to say that, for any real, putting it into a value,
casting that value without error, and pulling it out again will give the same real*)


Definition denote_cast (ty : Ty) (operand : Value) : UnhandledTree :=
    denote_eval_result (eval_cast ty operand).

(* A little proof that if a struct with members ms is a value, all the members are values *)
Lemma struct_value_members_are_values : forall ms, is_value (t_struct ms) -> Forall is_value (map fst ms).
Proof. intros ms H. inversion H. assumption. Qed.

(* Look up a member by name, using the proof that all members are values to
   return it as a Value *)
Fixpoint field_value (ms : list (Term * name)) (x : name) : Forall is_value (map fst ms) -> option Value :=
    match ms with
    | nil => fun _ => None
    | (tm, nm) :: ms' => fun H =>
        if String.eqb nm x
        then Some (mk_value (Forall_inv H))
        else field_value ms' x (Forall_inv_tail H)
    end.

(* None if v is not a struct, or has no member named x *)
Definition get_member (v : Value) (x : name) : option Value :=
    match val_term v as t return is_value t -> option Value with
    | t_struct ms => fun H => field_value ms x (struct_value_members_are_values ms H)
    | _ => fun _ => None
    end (val_is_value v).


(* Build a struct value out of member values *)
Definition struct_of_values (vs : list (Value * name)) : Value.
Proof.
    refine (v_struct (map (fun '(v, n) => (val_term v, n)) vs) _).
    induction vs as [| [v n] vs IH]; simpl; constructor.
    - exact (val_is_value v).
    - exact IH.
Defined.

(* Build an array value out of element values *)
Definition array_of_values (vs : list Value) : Value.
Proof.
    refine (v_array (map val_term vs) _).
    induction vs as [| v vs IH]; simpl; constructor.
    - exact (val_is_value v).
    - exact IH.
Defined.

(* A little proof that if an array with elements es is a value, all the elements are values *)
Lemma array_value_elems_are_values : forall es, is_value (t_array es) -> Forall is_value es.
Proof. intros es H. inversion H. assumption. Qed.

(* Turn terms which are all values into Values *)
Fixpoint values_of_terms (es : list Term) : Forall is_value es -> list Value :=
    match es with
    | nil => fun _ => nil
    | tm :: es' => fun H =>
        mk_value (Forall_inv H) :: values_of_terms es' (Forall_inv_tail H)
    end.

(* The elements of an array value. None if v is not an array *)
Definition array_elems (v : Value) : option (list Value) :=
    match val_term v as t return is_value t -> option (list Value) with
    | t_array es => fun H => Some (values_of_terms es (array_value_elems_are_values es H))
    | _ => fun _ => None
    end (val_is_value v).

Definition eval_array_elim (arr idx : Value) : EvalResult :=
    match array_elems arr, val_term idx with
    | Some elems, t_i64 i =>
        let len := Z.of_nat (length elems) in
        (* an index below zero counts from the end *)
        let i_pos := if (signed i <? 0)%Z then signed i + len else signed i in
        (* checked before Z.to_nat, because a nat is unary and a huge index would never
           finish converting *)
        if ((0 <=? i_pos) && (i_pos <? len))%Z%bool then
            match nth_error elems (Z.to_nat i_pos) with
            | Some v => EvalOk v
            | None => EvalOutOfBounds
            end
        else EvalOutOfBounds
    | _, _ => EvalIllTyped
    end.

(* Evaluate struct members in order. denote is a parameter outside of the fix so
   that the termination checker accepts passing denote_term to it *)
Definition denote_members (denote : Term -> UnhandledTree)
    : list (Term * name) -> itree AllE (list (Value * name)) :=
    fix go ms :=
        match ms with
        | nil => Ret nil
        | (tm, nm) :: ms' =>
            v <- denote tm ;;
            vs <- go ms' ;;
            Ret ((v, nm) :: vs)
        end.

(* Evaluate array elements in order *)
Definition denote_elems (denote : Term -> UnhandledTree)
    : list Term -> itree AllE (list Value) :=
    fix go es :=
        match es with
        | nil => Ret nil
        | tm :: es' =>
            v <- denote tm ;;
            vs <- go es' ;;
            Ret (v :: vs)
        end.

Fixpoint denote_term (o : Term) : UnhandledTree :=
    match o with
    | t_unit => Ret (v_unit : Value)
    | t_bool b => Ret (v_bool b : Value)
    | t_f64 f => Ret (v_f64 f : Value)
    | t_i64 x => Ret (v_i64 x : Value)
    | t_u64 x => Ret (v_u64 x : Value)
    | t_bin_op op t1 t2 =>
        lhs <- denote_term t1 ;;
        rhs <- denote_term t2 ;;
        denote_bin_op op lhs rhs
    | t_tlm_ident i =>
        trigger (GetTlm i)
    | t_cast ty tm =>
        operand <- denote_term tm ;;
        denote_cast ty operand
    | t_struct ms =>
        vs <- denote_members denote_term ms ;;
        Ret (struct_of_values vs)
    | t_array es =>
        vs <- denote_elems denote_term es ;;
        Ret (array_of_values vs)
    | t_struct_elim struct member_name =>
        struct_val <- denote_term struct ;;
        match get_member struct_val member_name with
        | Some v => Ret v
        | None => denote_eval_result EvalIllTyped
        end
    | t_array_elim a i =>
        arr <- denote_term a ;;
        idx <- denote_term i ;;
        denote_eval_result (eval_array_elim arr idx)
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


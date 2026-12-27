From Stdlib Require Import ZArith String List.
From Vellvm Require Import Floats Integers.

Definition name : Set := string.

Inductive Ty : Set :=
    | T_Unit : Ty
    | T_Bool : Ty
    | T_F64 : Ty
    | T_I64 : Ty
    | T_U64 : Ty
    | T_Top : Ty
    | T_Bot : Ty
    | T_Struct : list (Ty * name) -> Ty
    | T_Array : Ty * nat -> Ty
    .

Lemma Ty_eq_dec : forall a b : Ty, {a = b} + {a <> b}.
Proof.
    fix IH 1. decide equality.
    - apply list_eq_dec. decide equality. apply string_dec.
    - decide equality. apply Nat.eq_dec.
Defined.

Variant BinOp : Set :=
    | BinOp_Add
    .

Inductive Term : Set :=
    | t_unit : Term
    | t_bool : bool -> Term
    | t_f64 : float -> Term
    | t_i64 : @bit_int 64 -> Term
    | t_u64 : @bit_int 64 -> Term
    | t_bin_op : BinOp -> Term -> Term -> Term
    | t_tlm_ident : Z -> Term
    | t_cast : Ty -> Term -> Term
    | t_struct : list (Term * name) -> Term
    | t_array : list Term -> Term
    | t_struct_elim : Term -> name -> Term
    | t_array_elim : Term -> Term -> Term
    .

Inductive is_value : Term -> Prop :=
    | v_unit : is_value t_unit
    | v_bool : forall b, is_value (t_bool b)
    | v_f64 : forall f, is_value (t_f64 f)
    | v_i64 : forall x, is_value (t_i64 x)
    | v_u64 : forall x, is_value (t_u64 x)
    | v_struct : forall ms, Forall is_value (map fst ms) -> is_value (t_struct ms)
    | v_array : forall ms, Forall is_value ms -> is_value (t_array ms)
    .

Record Value : Set := mk_value {
    val_term :> Term;
    val_is_value : is_value val_term
    }.

Arguments mk_value {_} _.
Coercion mk_value : is_value >-> Value.

From Stdlib Require Import ZArith.
From Vellvm Require Import Floats Integers.

Inductive Ty : Set :=
    | T_Unit : Ty
    | T_Bool : Ty
    | T_Int : Ty
    | T_F64 : Ty
    | T_I64 : Ty
    | T_Top : Ty
    | T_Bot : Ty
    | T_Or : Ty -> Ty -> Ty
    | T_Singleton : Ty -> Value -> Ty
    .

Variant BinOp : Set :=
    | BinOp_Add
    .

Inductive Term : Set :=
    | t_unit : Term
    | t_bool : bool -> Term
    | t_int : Z -> Term
    | t_f64 : float -> Term
    | t_i64 : @bit_int 64 -> Term
    | t_bin_op : BinOp -> Term -> Term -> Term
    | t_tlm_ident : Z -> Term
    | t_cast : Ty -> Term -> Term
    .

Variant is_value : Term -> Prop :=
    | v_unit : is_value t_unit
    | v_bool : forall b, is_value (t_bool b)
    | v_int : forall z, is_value (t_int z)
    | v_f64 : forall f, is_value (t_f64 f)
    | v_i64 : forall x, is_value (t_i64 x)
    .

Record Value : Set := mk_value {
    val_term :> Term;
    val_is_value : is_value val_term
    }.

Arguments mk_value {_} _.
Coercion mk_value : is_value >-> Value.

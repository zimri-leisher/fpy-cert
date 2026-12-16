From Stdlib Require Import ZArith.
From FpyCert Require Import Syntax.


Declare Custom Entry fpy_term.
Declare Scope fpy_scope.
Open Scope fpy_scope.

(*

Variant Value : Set :=
    | v_unit : Value
    | v_bool : bool -> Value
    | v_int : Z -> Value
    | v_f64 : float -> Value
    | v_i64 : @bit_int 64 -> Value
    .

Variant BinOp : Set :=
    | BinOp_Add
    .

Inductive Term : Set :=
    | t_value : Value -> Term
    | t_bin_op : BinOp -> Term -> Term -> Term
    | t_tlm_ident : Z -> Term
    .
*)

Notation "<{ e }>" := e (e custom fpy_term at level 99) : fpy_scope.

Notation "'unit'" := (t_value v_unit) (in custom fpy_term at level 0) : fpy_scope.

Notation "'true'" := (t_value (v_bool true)) (in custom fpy_term at level 0) : fpy_scope.
Notation "'false'" := (t_value (v_bool false)) (in custom fpy_term at level 0) : fpy_scope.

Notation "n" := (t_value (v_int n%Z)) (in custom fpy_term at level 0, n bigint) : fpy_scope.

Notation "x + y" := (t_bin_op BinOp_Add x y) (in custom fpy_term at level 50, left associativity) : fpy_scope.
Notation "( x )" := x (in custom fpy_term at level 0, x at level 99) : fpy_scope.

Notation "'tlm' ( i )" := (t_tlm_ident i) (in custom fpy_term at level 0, i bigint) : fpy_scope.
From Stdlib Require Import ZArith.
From FpyCert Require Import Syntax.


Declare Custom Entry fpy_term.
Declare Custom Entry fpy_type.
Declare Scope fpy_scope.
Open Scope fpy_scope.

(*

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


    | T_Unit : Ty
    | T_Bool : Ty
    | T_Int : Ty
    | T_F64 : Ty
    | T_I64 : Ty
    | T_Or : Ty -> Ty -> Ty
    | T_Top : Ty
    | T_Bot : Ty
*)

Notation "<{ e }>" := e (e custom fpy_term at level 99) : fpy_scope.

Notation "'unit'" := T_Unit (in custom fpy_type at level 0) : fpy_scope.
Notation "'bool'" := T_Bool (in custom fpy_type at level 0) : fpy_scope.
Notation "'Int'" := T_Int (in custom fpy_type at level 0) : fpy_scope.
Notation "'I64'" := T_I64 (in custom fpy_type at level 0) : fpy_scope.
Notation "'F64'" := T_F64 (in custom fpy_type at level 0) : fpy_scope.
Notation "X | Y" := (T_Or X Y) (in custom fpy_type at level 99, left associativity) : fpy_scope.
Notation "'Any'" := T_Top (in custom fpy_type at level 0) : fpy_scope.
Notation "'Never'" := T_Bot (in custom fpy_type at level 0) : fpy_scope.


Notation "'unit'" := t_unit (in custom fpy_term at level 0) : fpy_scope.

Notation "'true'" := (t_bool true) (in custom fpy_term at level 0) : fpy_scope.
Notation "'false'" := (t_bool false) (in custom fpy_term at level 0) : fpy_scope.

Notation "n" := (t_int n%Z) (in custom fpy_term at level 0, n bigint) : fpy_scope.

Notation "x + y" := (t_bin_op BinOp_Add x y) (in custom fpy_term at level 50, left associativity) : fpy_scope.
Notation "( x )" := x (in custom fpy_term at level 0, x at level 99) : fpy_scope.

Notation "'tlm' ( i )" := (t_tlm_ident i) (in custom fpy_term at level 0, i bigint) : fpy_scope.

Notation "ty ( tm )" := (t_cast ty tm) (in custom fpy_term at level 0, ty custom fpy_type, tm custom fpy_term) : fpy_scope.

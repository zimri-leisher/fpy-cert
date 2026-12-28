From Stdlib Require Import String List.
From ExtLib Require Import Structures.Monads Data.Monads.OptionMonad.
From FpyCert Require Import Syntax State.
Import MonadNotation.
Open Scope monad_scope.


Definition bin_op_result_type (op : BinOp) (t1 t2 : Ty) : option Ty :=
    match t1, t2 with
        | T_F64, T_F64 => Some T_F64
        | T_I64, T_I64 => Some T_I64
        | T_U64, T_U64 => Some T_U64
        | _, _ => None
    end.

(* Whether a value of type `from` can be cast to type `to`. These are the casts which
[eval_cast] evaluates. *)
Definition can_cast (from to : Ty) : bool :=
    match from, to with
    | T_Unit, T_Unit
    | T_Bool, T_Bool => true
    | (T_I64 | T_U64 | T_F64), (T_I64 | T_U64 | T_F64) => true
    | _, _ => false
    end.

Fixpoint no_dup_names (xs : list string) : bool :=
    match xs with
    | nil => true
    | x :: xs' => negb (existsb (String.eqb x) xs') && no_dup_names xs'
    end.

(* type of the first member called [x] *)
Fixpoint field_ty (fs : list (Ty * name)) (x : name) : option Ty :=
    match fs with
    | nil => None
    | (ty, nm) :: fs' => if String.eqb nm x then Some ty else field_ty fs' x
    end.

Fixpoint type_of (ctx : tlm_ctx) (t : Term) : option Ty :=
    match t with
    | t_unit => Some T_Unit
    | t_bool _ => Some T_Bool
    | t_f64 _ => Some T_F64
    | t_i64 _ => Some T_I64
    | t_u64 _ => Some T_U64
    | t_bin_op op lhs rhs => 
        lhs_type <- type_of ctx lhs ;;
        rhs_type <- type_of ctx rhs ;;
        bin_op_result_type op lhs_type rhs_type
    | t_tlm_ident i => ctx i
    | t_cast ty tm =>
        from <- type_of ctx tm ;;
        if can_cast from ty then Some ty else None
    | t_struct ms =>
        if no_dup_names (map snd ms) then
            fs <- (
                fix members ms :=
                    match ms with
                    | nil => Some nil
                    | (tm, x) :: ms' =>
                        ty <- type_of ctx tm ;;
                        fs <- members ms' ;;
                        Some ((ty, x) :: fs)
                    end
            ) ms ;;
            Some (T_Struct fs)
        else None
    | t_array es =>
        let len := length es in
        ty <- (
            fix element_type es :=
                match es with
                | nil => None
                | tm :: nil => type_of ctx tm
                | tm :: es' =>
                    ty_of_es' <- element_type es' ;;
                    ty_of_tm <- type_of ctx tm ;;
                    if Ty_eq_dec ty_of_es' ty_of_tm then
                        Some ty_of_es'
                    else
                        None
                end
                
        ) es ;;
        Some (T_Array (ty, len))
    | t_struct_elim tm x =>
        match type_of ctx tm with
        | Some (T_Struct members) => field_ty members x
        | _ => None
        end
    | t_array_elim tm idx_tm =>
        match type_of ctx idx_tm with
        | Some T_I64 => match type_of ctx tm with
            | Some (T_Array (el_ty, len)) => Some el_ty
            | _ => None
            end
        | _ => None
        end
    end.


Inductive syn_typed (ctx : tlm_ctx) : Term -> Ty -> Prop :=
    | ST_Unit :
        syn_typed ctx t_unit T_Unit
    | ST_Bool :
        forall b, syn_typed ctx (t_bool b) T_Bool
    | ST_I64 :
        forall z, syn_typed ctx (t_i64 z) T_I64
    | ST_U64 :
        forall z, syn_typed ctx (t_u64 z) T_U64
    | ST_F64 :
        forall f, syn_typed ctx (t_f64 f) T_F64
    | ST_TlmIdent :
        forall i t,
        ctx i = Some t ->
        syn_typed ctx (t_tlm_ident i) t
    | ST_BinOp :
        forall o t1 t2 T1 T2 T3,
        syn_typed ctx t1 T1 ->
        syn_typed ctx t2 T2 ->
        bin_op_result_type o T1 T2 = Some T3 ->
        syn_typed ctx (t_bin_op o t1 t2) T3
    | ST_Cast :
        forall ty tm from,
        syn_typed ctx tm from ->
        can_cast from ty = true ->
        syn_typed ctx (t_cast ty tm) ty
    | ST_Struct :
        forall ms fs,
        (* no duplicate member names *)
        NoDup (map snd ms) ->
        (* type names same as term names *)
        map snd ms = map snd fs ->
        (* terms are typed correctly *)
        Forall2 (syn_typed ctx) (map fst ms) (map fst fs) ->
        syn_typed ctx (t_struct ms) (T_Struct fs)
    | ST_Array :
        forall el_ty member_tms,
        member_tms <> nil ->
        Forall (fun tm => syn_typed ctx tm el_ty) member_tms ->
        syn_typed ctx (t_array member_tms) (T_Array (el_ty, length member_tms))
    | ST_StructElim :
        forall tm x fs ty,
        syn_typed ctx tm (T_Struct fs) ->
        field_ty fs x = Some ty ->
        syn_typed ctx (t_struct_elim tm x) ty
    | ST_ArrayElim :
        forall tm idx_tm el_ty len,
        syn_typed ctx idx_tm T_I64 ->
        syn_typed ctx tm (T_Array (el_ty, len)) ->
        syn_typed ctx (t_array_elim tm idx_tm) el_ty
    .

Definition type_checking_sound : Prop := forall ctx term ty,
    type_of ctx term = Some ty -> syn_typed ctx term ty.

Definition type_checking_complete : Prop := forall ctx term ty,
    syn_typed ctx term ty -> type_of ctx term = Some ty.

(* Inductive signedness : Type := Signed | Unsigned.
Inductive int_width : Type := IW8 | IW16 | IW32 | IW64.
Inductive float_width : Type := FW32 | FW64.

Variant typ : Type :=
    | T_Int (s : signedness) (w : int_width)
    | T_Float (w : float_width)
    | T_Unit
    | T_True
    | T_False
    | T_Top
    | T_Bot
    | T_Or (a b : typ)
    | T_And (a b : typ)
    | T_Singleton (a : typ) (v : value).

Definition type_bits (t : typ) : positive :=
    match t with
    | T_Int _ w => 
        match w with IW8 => 8 | IW16 => 16 | IW32 => 32 | IW64 => 64 end
    | T_Float w => 
        match w with FW32 => 32 | FW64 => 64 end
    | T_Bool => 1
    end.

Notation Bool := (T_Bool).
Notation I8 := (T_Int Signed IW8).
Notation I16 := (T_Int Signed IW16).
Notation I32 := (T_Int Signed IW32).
Notation I64 := (T_Int Signed IW64).
Notation U8 := (T_Int Unsigned IW8).
Notation U16 := (T_Int Unsigned IW16).
Notation U32 := (T_Int Unsigned IW32).
Notation U64 := (T_Int Unsigned IW64).
Notation F32 := (T_Float FW32).
Notation F64 := (T_Float FW64).

Definition int_types : list typ := [I8; I16; I32; I64; U8; U16; U32; U64].

Definition float_types : list typ := [F32; F64].

Definition context := string -> option typ.

Open Scope Z_scope.
Open Scope monad_scope.

Coercion Zpos : positive >-> Z.

Definition int_min (s : signedness) (bits : positive) : Z :=
    match s with
        | Unsigned => 0
        | Signed => -(2 ^ (bits - 1))
    end.

Definition int_max (s : signedness) (bits : positive) : Z :=
    match s with
        | Unsigned => 2 ^ bits - 1
        | Signed => 2 ^ (bits - 1) - 1
    end.

Definition check_subtype (t1 t2 : typ) : bool :=
    match t1, t2 with
        | T_Int s1 w1, T_Int s2 w2 => 
            ((int_min s1 (type_bits t1)) >=? (int_min s2 (type_bits t2))) && 
            ((int_max s1 (type_bits t1)) <=? (int_max s2 (type_bits t2)))
        | T_Float w1, T_Float w2 => type_bits t1 <=? type_bits t2
        | T_Bool, T_Bool => true
        | _, _ => false
    end.

Definition common_type (t1 t2 : typ) : option typ :=
    match t1, t2 with
        | T_Int _ _, T_Int _ _ => 
            find (fun t => is_subtype t1 t && is_subtype t2 t) int_types
        | T_Float _, T_Float _ =>
            find (fun t => is_subtype t1 t && is_subtype t2 t) float_types
        | T_Bool, T_Bool => Some T_Bool
        | _, _ => None
    end.


Variant value : Set :=
    | VInt (s : signedness) (w : int_width) (x: @bit_int (type_bits w))
    | VF32 (x : Floats.float32)
    | VF64 (x : Floats.float)
    | VTrue
    | VFalse
    | VUnit
    .



Fixpoint type_of (c : context) (e : expr) : option typ :=
    match e with
    | IntLiteral x => Some I64
    (* | FloatLiteral y => Some F64 *)
    | Plus a b => 
        ty_a <- type_of c a ;;
        ty_b <- type_of c b ;;
        common_type ty_a ty_b
    end.


Definition firstorder_val (v : value) : Prop :=
    v = VUnit \/ v = VTrue \/ v = VFalse


Inductive is_subtype : context -> typ -> typ -> Prop :=
    | S_Refl : forall Gamma a,
        is_subtype Gamma a a
    | S_Trans : forall Gamma a b c,
        is_subtype Gamma a b \/ is_subtype Gamma b c ->
        is_subtype Gamma a c
    | S_Top : forall Gamma a,
        is_subtype Gamma a T_Top
    | S_Bot : forall Gamma a,
        is_subtype Gamma T_Bot a
    | S_OrLeft : forall Gamma a b,
        is_subtype Gamma a (T_Or a b)
    | S_OrRight : forall Gamma a b,
        is_subtype Gamma b (T_Or a b)
    | S_Or : forall Gamma a b c,
        is_subtype Gamma a c /\ is_subtype Gamma b c ->
        is_subtype Gamma (T_Or a b) c
    | S_AndLeft : forall Gamma a b,
        is_subtype Gamma (T_And a b) a
    | S_AndRight : forall Gamma a b,
        is_subtype Gamma (T_And a b) b
    | S_And : forall Gamma a b c,
        is_subtype Gamma c a /\ is_subtype Gamma c b ->
        is_subtype c (T_And a b)
    | S_SingletonBase : forall Gamma a v,
        is_subtype Gamma (T_Singleton a v) a
    | S_Singleton : forall Gamma a b v,
        is_subtype Gamma a b -> 
        is_subtype Gamma (T_Singleton a v) (T_Singleton b v)
    .


Variant op_compat : op -> typ -> Prop :=
    | OC_AddInt :
        forall s w,
        op_compat Op_Add (T_Int s w)
    | OC_AddFloat :
        forall w,
        op_compat Op_Add (T_Float w)
    .

Definition result_type (o: op) (t: typ) : typ :=
    F64.

Inductive has_type : context -> expr -> typ -> Prop :=
    | HT_Unit : forall Gamma,
        has_type Gamma E_Unit T_Unit
    | HT_True : forall Gamma,
        has_type Gamma E_True T_True
    | HT_False : forall Gamma,
        has_type Gamma E_False T_False
    | HT_I64 : forall Gamma x,
        has_type Gamma (IntLiteral x) I64
    | HT_Sub : forall Gamma v a b,
        has_type Gamma v a /\ is_subtype Gamma a b ->
        has_type Gamma v b
    | HT_Self : forall Gamma v a,
        firstorder a -> has_type v (T_Singleton a v)
    (* | HT_F64 : forall Gamma x,
        has_type Gamma (FloatLiteral x) F64 *)
    | HT_BinOp : forall v1 v2 a op,
        has_type Gamma v1 a /\ has_type v2 a /\ op_compat op a ->
        has_type Gamma  *)




From Stdlib Require Import ZArith List.
From Vellvm Require Import Floats Integers.
From FpyCert Require Import Syntax.

Import ListNotations.


(* What @panic is called with *)

Definition tlm_not_found_code : Z := 3. (* TLM_CHAN_NOT_FOUND *)
Definition out_of_bounds_code : Z := 11. (* ARRAY_OUT_OF_BOUNDS *)
Definition overflow_code : Z := 12. (* ARITHMETIC_OVERFLOW *)
Definition invalid_bool_code : Z := 20. (* DESERIALIZE_ERROR_INVALID_BOOL *)
Definition inexact_code : Z := 21. (* Fpy doesn't have this one *)


(* F Prime's serialization *)

(* The number of bytes in a Fw.Time serialized value *)
Definition time_size : Z := 11.

(* The number of bytes in a serialized value of type ty. Channels can't have the other types. *)
Definition serialized_size (ty : Ty) : option Z :=
    match ty with
    | T_Bool => Some 1
    | T_I64 | T_U64 | T_F64 => Some 8
    | _ => None
    end%Z.

(* The byte which a serialized true is, and a serialized false. *)
Definition serialized_true : Z := 255. (* FW_SERIALIZE_TRUE_VALUE *)
Definition serialized_false : Z := 0. (* FW_SERIALIZE_FALSE_VALUE *)

(* The number whose bytes these are, highest first *)
Definition of_big_endian (bytes : list (@Integers.bit_int 8)) : Z :=
    fold_left (fun z b => (z * 256 + Integers.unsigned b)%Z) bytes 0%Z.

(* The scalar of type ty whose serialized bytes are the number x, if there is one. An
integer or a float is serialized as its bits. *)
Definition scalar_of_bits (ty : Ty) (x : Z) : option Value :=
    match ty with
    | T_Bool =>
        if (x =? serialized_true)%Z then Some (v_bool true : Value)
        else if (x =? serialized_false)%Z then Some (v_bool false : Value)
        else None
    | T_I64 => Some (v_i64 (Integers.repr x) : Value)
    | T_U64 => Some (v_u64 (Integers.repr x) : Value)
    | T_F64 => Some (v_f64 (Float.of_bits (Integers.repr x)) : Value)
    | _ => None
    end.

(* `deserialize ty bytes`: the value of type ty whose serialization is bytes, if there is
one. *)
Definition deserialize (ty : Ty) (bytes : list (@Integers.bit_int 8)) : option Value :=
    match serialized_size ty with
    | Some size =>
        if (Z.of_nat (length bytes) =? size)%Z
        then scalar_of_bits ty (of_big_endian bytes)
        else None
    | None => None
    end.

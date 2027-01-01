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

(* The number of bytes of a value of type ty. Channels can't have the other types. *)
(* FIXME shouldn't this be like serialized_size? *)
Definition tlm_size (ty : Ty) : option Z :=
    match ty with
    | T_Bool => Some 1
    | T_I64 | T_U64 | T_F64 => Some 8
    | _ => None
    end%Z.

(* The number whose bytes these are, highest first *)
Definition of_big_endian (bytes : list (@Integers.bit_int 8)) : Z :=
    fold_left (fun z b => (z * 256 + Integers.unsigned b)%Z) bytes 0%Z.

(* The 64 bits which 8 bytes are, highest byte first. None if there aren't 8. *)
(* FIXME we're going to add all the scalar fprime types so design accordingly*)
Definition bits_of_bytes (bytes : list (@Integers.bit_int 8)) : option (@Integers.bit_int 64) :=
    if Nat.eqb (length bytes) 8 then Some (Integers.repr (of_big_endian bytes)) else None.

(* `deserialize ty bytes`: the value of type ty whose serialization is bytes, if there is
one. *)
Definition deserialize (ty : Ty) (bytes : list (@Integers.bit_int 8)) : option Value :=
    match ty with
    | T_Bool =>
        match bytes with
        | [b] =>
        (* fixme the 255 and 0 should be constants. eventually they will come from the dictionary *)
            if Integers.eq b (Integers.repr 255) then Some (v_bool true : Value)
            else if Integers.eq b (Integers.repr 0) then Some (v_bool false : Value)
            else None
        | _ => None
        end
    | T_I64 => option_map (fun x => v_i64 x : Value) (bits_of_bytes bytes)
    | T_U64 => option_map (fun x => v_u64 x : Value) (bits_of_bytes bytes)
    (* a double is serialized as its bits *)
    | T_F64 => option_map (fun x => v_f64 (Float.of_bits x) : Value) (bits_of_bytes bytes)
    | _ => None
    end.

(** The whole compiler, from text to text: an FpyE program, and the telemetry channels it
    may read, to an LLVM module. *)

From Stdlib Require Import ZArith NArith String List DecimalString.
From Vellvm Require Import Syntax.
From FpyCert Require Import Syntax State FpyGrammar Lexer Parser EmitLLVM.

Import ListNotations.
Local Open Scope string_scope.


(* Channels *)

(* The channels text lists each channel's number and then its type, with the tokens
and comments of FpyE:

    7 I64
    8 F64  # battery voltage
*)
Fixpoint read_channels (ts : list token) : token + list (Z * Ty) :=
    match ts with
    | [] | EOF _ :: _ => inr []
    | NEWLINE _ :: ts' => read_channels ts'
    | INT (_, id) :: TYPE (_, ty) :: ts' =>
        match read_channels ts' with
        | inl t => inl t
        | inr channels => inr ((id, ty) :: channels)
        end
    | INT _ :: t :: _ | t :: _ => inl t
    end.

Definition parse_channels (text : string) : ParseError + tlm_ctx :=
    match lex text with
    | inl (pos, msg) => inl (error_at text pos msg)
    | inr ts =>
        match read_channels ts with
        | inl t => inl (error_at text (token_pos t) ("unexpected " ++ show_token t))
        | inr channels => inr (ctx_of channels)
        end
    end.


(* Text *)

Definition show_N (n : N) : string := NilEmpty.string_of_uint (N.to_uint n).

Definition show_parse_error (e : ParseError) : string :=
    "line " ++ show_N (line e) ++ ", column " ++ show_N (column e) ++ ": " ++ message e.

Definition show_emit_error (e : EmitError) : string :=
    match e with
    | EE_IllTyped msg => "type error: " ++ msg
    | EE_Unsupported msg => "not supported: " ++ msg
    end.

Fixpoint show_rep (r : Rep) : string :=
    match r with
    | R_Unit => "unit"
    | R_Bool => "bool"
    | R_I64 => "I64"
    | R_U64 => "U64"
    | R_F64 => "F64"
    | R_Struct ms => "{" ++ String.concat ", " (map (fun m => snd m ++ ": " ++ show_rep (fst m)) ms) ++ "}"
    | R_Array r' len => "[" ++ show_rep r' ++ " x " ++ show_N (N.of_nat len) ++ "]"
    end.

(* Vellvm's printer leaves out the attributes of a declaration, which say where wasm finds
the host's functions *)
Definition show_entity (e : toplevel_entity typ (block typ * list (block typ))) : string :=
    match e with
    | TLE_Declaration d => show_tle e ++ " " ++ String.concat " " (map show_fn_attr (dc_attrs d))
    | _ => show_tle e
    end.

(* The module as LLVM text, with a comment that says how to read what @fpy_main returns *)
Definition show_program (p : LLVMProgram) : string :=
    "; @fpy_main returns: " ++ show_rep (ret_rep p) ++ String newline
        (String.concat (String newline (String newline "")) (map show_entity (module p))).


(* Compiler *)

Variant CompileResult :=
    | Compiled (llvm : string)
    | ChannelsError (msg : string)
    | ProgramError (msg : string)
    .

Definition compile (channels source : string) : CompileResult :=
    match parse_channels channels with
    | inl e => ChannelsError (show_parse_error e)
    | inr ctx =>
        match parse source with
        | inl e => ProgramError (show_parse_error e)
        | inr t =>
            match emit_program ctx t with
            | inl e => ProgramError (show_emit_error e)
            | inr p => Compiled (show_program p)
            end
        end
    end.

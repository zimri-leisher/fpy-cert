From Stdlib Require Import ZArith NArith String Ascii List.
From FpyCert Require Import Syntax FpyGrammar Lexer.

Import ListNotations MenhirLibParser.Inter.
Local Open Scope string_scope.


(* Errors *)

Record ParseError := {
    line : N; (* both start at 1 *)
    column : N;
    message : string;
    }.

(* The line and column of the character at pos, if s starts at this line and column *)
Fixpoint line_column (pos : N) (s : string) (line column : N) : N * N :=
    match pos, s with
    | 0%N, _ | _, EmptyString => (line, column)
    | _, String c s' =>
        if (c =? newline)%char
        then line_column (pos - 1) s' (line + 1) 1
        else line_column (pos - 1) s' line (column + 1)
    end.

Definition error_at (src : string) (pos : N) (msg : string) : ParseError :=
    let (line, column) := line_column pos src 1 1 in
    {| line := line; column := column; message := msg |}.

Definition show_token (t : token) : string :=
    match t with
    | INT _ => "integer"
    | FLOAT _ => "float"
    | TYPE _ => "type name"
    | NAME (_, x) => "name " ++ x
    | UNIT _ => "unit"
    | TRUE _ => "True"
    | FALSE _ => "False"
    | TLM _ => "tlm"
    | PLUS _ => "+"
    | MINUS _ => "-"
    | LPAREN _ => "("
    | RPAREN _ => ")"
    | LBRACKET _ => "["
    | RBRACKET _ => "]"
    | LBRACE _ => "{"
    | RBRACE _ => "}"
    | COMMA _ => ","
    | COLON _ => ":"
    | DOT _ => "."
    | NEWLINE _ => "end of line"
    | EOF _ => "end of input"
    end.


(* Parser *)

(* Menhir's parser reads from an infinite stream *)
CoFixpoint eofs (pos : N) : buffer := Buf_cons (EOF pos) (eofs pos).

Definition to_buffer (src : string) (ts : list token) : buffer :=
    (ts ++ eofs (N.of_nat (String.length src)))%buf.

(* Menhir's parser does at most 2^log_steps steps *)
Definition log_steps : nat := 50.

Definition parse (src : string) : ParseError + Term :=
    match lex src with
    | inl (pos, msg) => inl (error_at src pos msg)
    | inr ts =>
        match program log_steps (to_buffer src ts) with
        | Parsed_pr t _ => inr t
        | Fail_pr_full _ t => inl (error_at src (token_pos t) ("unexpected " ++ show_token t))
        | Timeout_pr => inl (error_at src 0 "expression is too big")
        end
    end.

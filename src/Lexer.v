From Stdlib Require Import ZArith NArith String Ascii List Bool.
From Flocq Require Import IEEE754.Binary.
From Vellvm Require Import Floats.
From FpyCert Require Import Syntax FpyGrammar.

Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope string_scope.

(* The tokens are the ones of Fpy's grammar.lark, except that the names of types, `tlm`
and `unit` are keywords here. Every other name is a NAME, which the grammar only has as
the name of a struct member. *)


(* Characters. "009" is the character with code 9, and so on. *)

Definition in_range (lo hi c : ascii) : bool := ((lo <=? c) && (c <=? hi))%char.

(* The value of a digit in this base *)
Definition digit_value (base : Z) (c : ascii) : option Z :=
    let code := Z.of_N (N_of_ascii c) in
    let value :=
        if in_range "0" "9" c then Some (code - 48)%Z
        else if in_range "a" "z" c then Some (code - 97 + 10)%Z
        else if in_range "A" "Z" c then Some (code - 65 + 10)%Z
        else None in
    match value with
    | Some d => if (d <? base)%Z then Some d else None
    | None => None
    end.

Definition is_digit (c : ascii) : bool := in_range "0" "9" c.

Definition is_name_start (c : ascii) : bool :=
    in_range "a" "z" c || in_range "A" "Z" c || (c =? "_")%char.

Definition is_name_char (c : ascii) : bool := is_name_start c || is_digit c.

Definition is_space (c : ascii) : bool := (c =? " ")%char || (c =? "009")%char || (c =? "012")%char.

Definition starts_with (p : ascii -> bool) (s : string) : bool :=
    match s with
    | String c _ => p c
    | EmptyString => false
    end.

(* The characters at the start of s which satisfy p *)
Fixpoint take_while (p : ascii -> bool) (s : string) : string :=
    match s with
    | String c rest => if p c then String c (take_while p rest) else ""
    | EmptyString => ""
    end.


(* Numbers *)

Record Digits := {
    value : Z; (* of all the digits, including the ones from before *)
    count : nat; (* how many digits *)
    chars : nat; (* how many characters, including underscores *)
    rest : string; (* what is after them *)
    }.

(* Reads digits, which may have single underscores between them. `acc` is the value of the
digits before s. *)
Fixpoint read_digits (base acc : Z) (s : string) : Digits :=
    let stop := {| value := acc; count := 0; chars := 0; rest := s |} in
    let next d skipped s' :=
        let ds := read_digits base (acc * base + d) s' in
        {| value := value ds; count := S (count ds); chars := skipped + S (chars ds); rest := rest ds |} in
    match s with
    | String c s' =>
        match digit_value base c with
        | Some d => next d 0 s'
        | None =>
            match s' with
            | String c' s'' =>
                match (if (c =? "_")%char then digit_value base c' else None) with
                | Some d => next d 1 s''
                | None => stop
                end
            | EmptyString => stop
            end
        end
    | EmptyString => stop
    end.

Variant Literal :=
    | Lit_Int (z : Z)
    | Lit_Float (f : float)
    .

(* m * 10^e, correctly rounded *)
Definition float_of_decimal (m e : Z) : string + Literal :=
    match m with
    | Zpos m =>
        let f := Float.from_parsed 10 m e in
        if is_finite _ _ f then inr (Lit_Float f) else inl "float literal is out of range"
    | _ => inr (Lit_Float Float.zero)
    end.

(* The exponent of a float literal and the number of characters in it, if s starts with one *)
Definition read_exponent (s : string) : option (Z * nat) :=
    let digits sign len s :=
        if starts_with is_digit s
        then let e := read_digits 10 0 s in Some ((sign * value e)%Z, len + chars e)
        else None in
    match s with
    | String c s' =>
        if (c =? "e")%char || (c =? "E")%char
        then
            match s' with
            | String "+" s'' => digits 1%Z 2 s''
            | String "-" s'' => digits (-1)%Z 2 s''
            | _ => digits 1%Z 1 s'
            end
        else None
    | EmptyString => None
    end.

(* Reads a number from s, which starts with a digit, or with a dot and a digit. Returns the
number and how many characters it has. *)
Definition read_number (s : string) : string + (Literal * nat) :=
    match s with
    | String "0" (String ("x" | "X") s') =>
        let ds := read_digits 16 0 s' in
        match count ds with
        | O => inl "hex literal has no digits"
        | S _ => inr (Lit_Int (value ds), 2 + chars ds)
        end
    | _ =>
        let whole := read_digits 10 0 s in
        let frac :=
            match rest whole with
            | String "." s' => if starts_with is_digit s' then Some (read_digits 10 (value whole) s') else None
            | _ => None
            end in
        let (mantissa, len) :=
            match frac with
            | Some ds => (ds, chars whole + 1 + chars ds)
            | None => (whole, chars whole)
            end in
        let frac_digits :=
            match frac with
            | Some ds => Z.of_nat (count ds)
            | None => 0%Z
            end in
        let float e len :=
            match float_of_decimal (value mantissa) (e - frac_digits) with
            | inl err => inl err
            | inr f => inr (f, len)
            end in
        match read_exponent (rest mantissa), frac with
        | Some (e, exp_len), _ => float e (len + exp_len)
        | None, Some _ => float 0%Z len
        | None, None =>
            if starts_with (fun c => (c =? "0")%char) s && negb (value whole =? 0)%Z
            then inl "integer literal starts with 0"
            else inr (Lit_Int (value whole), len)
        end
    end.


(* Tokens *)

Definition keyword (pos : N) (name : string) : option token :=
    match name with
    | "True" => Some (TRUE pos)
    | "False" => Some (FALSE pos)
    | "unit" => Some (UNIT pos)
    | "tlm" => Some (TLM pos)
    | "bool" => Some (TYPE (pos, T_Bool))
    | "I64" => Some (TYPE (pos, T_I64))
    | "U64" => Some (TYPE (pos, T_U64))
    | "F64" => Some (TYPE (pos, T_F64))
    | "Any" => Some (TYPE (pos, T_Top))
    | "Never" => Some (TYPE (pos, T_Bot))
    | _ => None
    end%string.

Definition token_pos (t : token) : N :=
    match t with
    | INT (pos, _) | FLOAT (pos, _) | TYPE (pos, _) | NAME (pos, _) => pos
    | UNIT pos | TRUE pos | FALSE pos | TLM pos
    | PLUS pos | MINUS pos | LPAREN pos | RPAREN pos
    | LBRACKET pos | RBRACKET pos | LBRACE pos | RBRACE pos
    | COMMA pos | COLON pos | DOT pos
    | NEWLINE pos | EOF pos => pos
    end.

Definition newline : ascii := "010"%char.
Definition carriage_return : ascii := "013"%char.

(* The number of characters in the newline at the start of s, or 0 if there isn't one *)
Definition newline_length (s : string) : nat :=
    match s with
    | String c s' =>
        if (c =? newline)%char then 1
        else if (c =? carriage_return)%char && starts_with (fun c' => (c' =? newline)%char) s' then 2
        else 0
    | EmptyString => 0
    end.

(* If there are only spaces before the next newline: the number of characters up to its end *)
Fixpoint blank_line_length (s : string) : option nat :=
    match s with
    | String c s' =>
        if is_space c then option_map S (blank_line_length s')
        else
            match newline_length s with
            | O => None
            | len => Some len
            end
    | EmptyString => None
    end.

(* What is at the start of the source. `len` is how many characters it has. *)
Variant Lexeme :=
    | Lex_Token (t : token) (len : nat)
    | Lex_Ignore (len : nat)
    | Lex_Error (msg : string)
    .

(* The next lexeme of s, which is not empty and starts at pos *)
Definition read_lexeme (pos : N) (s : string) : Lexeme :=
    match s with
    | EmptyString => Lex_Ignore 0
    | String c s' =>
        if is_space c then Lex_Ignore 1
        else if (0 <? newline_length s)%nat then Lex_Token (NEWLINE pos) (newline_length s)
        else if (c =? "#")%char then Lex_Ignore (String.length (take_while (fun c => negb (c =? newline)%char) s))
        else if is_digit c || ((c =? ".")%char && starts_with is_digit s') then
            match read_number s with
            | inl err => Lex_Error err
            | inr (Lit_Int z, len) =>
                (* integers are I64s *)
                if (z <? 2 ^ 63)%Z then Lex_Token (INT (pos, z)) len
                else Lex_Error "integer literal is out of range"
            | inr (Lit_Float f, len) => Lex_Token (FLOAT (pos, f)) len
            end
        else if is_name_start c then
            let name := take_while is_name_char s in
            match keyword pos name with
            | Some t => Lex_Token t (String.length name)
            | None => Lex_Token (NAME (pos, name)) (String.length name)
            end
        else
            match c with
            | "+"%char => Lex_Token (PLUS pos) 1
            | "-"%char => Lex_Token (MINUS pos) 1
            | "("%char => Lex_Token (LPAREN pos) 1
            | ")"%char => Lex_Token (RPAREN pos) 1
            | "["%char => Lex_Token (LBRACKET pos) 1
            | "]"%char => Lex_Token (RBRACKET pos) 1
            | "{"%char => Lex_Token (LBRACE pos) 1
            | "}"%char => Lex_Token (RBRACE pos) 1
            | ","%char => Lex_Token (COMMA pos) 1
            | ":"%char => Lex_Token (COLON pos) 1
            | "."%char => Lex_Token (DOT pos) 1
            | "\"%char =>
                (* the line continues on the next one *)
                match blank_line_length s' with
                | Some len => Lex_Ignore (S len)
                | None => Lex_Error "unexpected character \"
                end
            | _ => Lex_Error ("unexpected character " ++ String c "")
            end
    end.

(* The tokens of s, or an error and its position.

pos: the position of s in the source
depth: how many parentheses, brackets and braces are open. Newlines between them are ignored.
skip: how many characters of s are part of the previous lexeme *)
Fixpoint lex_from (pos : N) (depth skip : nat) (s : string) : (N * string) + list token :=
    match s, skip with
    | EmptyString, _ => inr [EOF pos]
    | String _ s', S skip => lex_from (pos + 1) depth skip s'
    | String _ s', O =>
        match read_lexeme pos s with
        | Lex_Error msg => inl (pos, msg)
        | Lex_Ignore len => lex_from (pos + 1) depth (len - 1) s'
        | Lex_Token t len =>
            let depth' :=
                match t with
                | LPAREN _ | LBRACKET _ | LBRACE _ => S depth
                | RPAREN _ | RBRACKET _ | RBRACE _ => depth - 1
                | _ => depth
                end in
            match lex_from (pos + 1) depth' (len - 1) s', t, depth with
            | inl err, _, _ => inl err
            | inr ts, NEWLINE _, S _ => inr ts
            | inr ts, _, _ => inr (t :: ts)
            end
        end
    end.

Definition lex (src : string) : (N * string) + list token := lex_from 0 0 0 src.

/* The grammar of FpyE. Menhir generates FpyGrammar.v from this file, which has a parser and
a proof that it accepts exactly this grammar.

The rules are named after the ones in Fpy's grammar.lark. Operators which Term doesn't have
yet are left out, and so are their rules.

Menhir only accepts the grammar if it's LR(1). There are no precedence declarations: an
operator which binds tighter has its own rule, as in grammar.lark. */

%{
From Stdlib Require Import ZArith NArith.
From Vellvm Require Import Floats Integers.
From FpyCert Require Import Syntax.
%}

/* Every token has its position in the source (a number of characters), for error messages.
An INT is at most 2^63 - 1: integer literals are I64s, and the lexer rejects larger ones. */
%token <N * Z> INT
%token <N * float> FLOAT
%token <N * Ty> TYPE
%token <N * name> NAME
%token <N> UNIT TRUE FALSE TLM
%token <N> PLUS MINUS LPAREN RPAREN
%token <N> LBRACKET RBRACKET LBRACE RBRACE COMMA COLON DOT
%token <N> NEWLINE EOF

%start <Term> program
%type <Term> expr sum factor atom_expr anon_struct anon_array
%type <list (Term * name)> anon_struct_members
%type <Term * name> anon_struct_member
%type <list Term> anon_array_elements
%type <Ty> type_name
%type <unit> newlines

%%

program: newlines e=expr newlines EOF { e }

newlines:
| /* nothing */ { tt }
| newlines NEWLINE { tt }

expr: e=sum { e }

sum:
| l=sum PLUS r=factor { t_bin_op BinOp_Add l r }
| e=factor { e }

/* Term has no unary minus, so it's only for literals */
factor:
| MINUS n=INT { t_i64 (Integers.repr (- snd n)) }
| MINUS f=FLOAT { t_f64 (Float.neg (snd f)) }
| e=atom_expr { e }

atom_expr:
| e=atom_expr LBRACKET i=expr RBRACKET { t_array_elim e i }
| e=atom_expr DOT x=NAME { t_struct_elim e (snd x) }
| n=INT { t_i64 (Integers.repr (snd n)) }
| f=FLOAT { t_f64 (snd f) }
| TRUE { t_bool true }
| FALSE { t_bool false }
| UNIT { t_unit }
| TLM LPAREN chan=INT RPAREN { t_tlm_ident (snd chan) }
| ty=type_name LPAREN e=expr RPAREN { t_cast ty e }
| LPAREN e=expr RPAREN { e }
| e=anon_struct { e }
| e=anon_array { e }

/* {} or {member1: value1, member2: value2, ...}. A comma may follow the last member. */
anon_struct:
| LBRACE RBRACE { t_struct nil }
| LBRACE ms=anon_struct_members RBRACE { t_struct ms }

anon_struct_members:
| m=anon_struct_member { cons m nil }
| m=anon_struct_member COMMA { cons m nil }
| m=anon_struct_member COMMA ms=anon_struct_members { cons m ms }

anon_struct_member: x=NAME COLON e=expr { (e, snd x) }

/* [] or [expr, expr, ...]. A comma may follow the last element. */
anon_array:
| LBRACKET RBRACKET { t_array nil }
| LBRACKET es=anon_array_elements RBRACKET { t_array es }

anon_array_elements:
| e=expr { cons e nil }
| e=expr COMMA { cons e nil }
| e=expr COMMA es=anon_array_elements { cons e es }

type_name:
| ty=TYPE { snd ty }
| UNIT { T_Unit }

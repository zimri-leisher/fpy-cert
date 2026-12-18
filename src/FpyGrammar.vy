/* The grammar of FpyE. Menhir generates FpyGrammar.v from this file, which has a parser and
a proof that it accepts exactly this grammar.

The rules are named after the ones in Fpy's grammar.lark. Operators which Term doesn't have
yet are left out, and so are their rules.

Menhir only accepts the grammar if it's LR(1). There are no precedence declarations: an
operator which binds tighter has its own rule, as in grammar.lark. */

%{
From Stdlib Require Import ZArith NArith.
From Vellvm Require Import Floats.
From FpyCert Require Import Syntax.
%}

/* Every token has its position in the source (a number of characters), for error messages */
%token <N * Z> INT
%token <N * float> FLOAT
%token <N * Ty> TYPE
%token <N> UNIT TRUE FALSE TLM
%token <N> PLUS MINUS LPAREN RPAREN
%token <N> NEWLINE EOF

%start <Term> program
%type <Term> expr sum factor atom_expr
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
| MINUS n=INT { t_int (- snd n) }
| MINUS f=FLOAT { t_f64 (Float.neg (snd f)) }
| e=atom_expr { e }

atom_expr:
| n=INT { t_int (snd n) }
| f=FLOAT { t_f64 (snd f) }
| TRUE { t_bool true }
| FALSE { t_bool false }
| UNIT { t_unit }
| TLM LPAREN chan=INT RPAREN { t_tlm_ident (snd chan) }
| ty=type_name LPAREN e=expr RPAREN { t_cast ty e }
| LPAREN e=expr RPAREN { e }

type_name:
| ty=TYPE { snd ty }
| UNIT { T_Unit }

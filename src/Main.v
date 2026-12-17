From Stdlib Require Import ZArith String List.
From FpyCert Require Import Syntax State Notation Denote Evaluate SyntacticTyping.
Import ListNotations.

Definition env : tlm_env := env_of [].


Definition example : Term := <{ I64() }>.

Compute eval_term 100 example env.
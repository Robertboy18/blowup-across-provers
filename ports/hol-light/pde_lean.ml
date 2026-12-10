(* ========================================================================= *)
(* Lean and Mathlib conventions used in the BlowupZoo statements, and some   *)
(* calculus helpers.                                                         *)
(*                                                                           *)
(*   lean_deriv f x      Mathlib deriv f x: the derivative where f is        *)
(*                       differentiable at x, and 0 elsewhere.               *)
(*   lean_rpow x y       Real.rpow x y = Re((x:C)^(y:C)): for x = 0 it is 1  *)
(*                       or 0 as y = 0 or not, exp(log x * y) for x > 0 and  *)
(*                       exp(log(-x) * y) * cos(y * pi) for x < 0           *)
(*                       (Real.rpow_def_of_pos, Real.rpow_def_of_neg).       *)
(*   is_greatest s a     IsGreatest s a: a is in s and bounds s from above.  *)
(*   tendsto_at_top f l  Filter.Tendsto f l atTop: for every b, eventually   *)
(*                       b <= f x along l (Filter.tendsto_atTop).            *)
(*   lean_integral s f   the Bochner integral (Lean: integral x in s, f x)   *)
(*                       of f on s: the Lebesgue integral if f is            *)
(*                       integrable on s, and 0 otherwise.                   *)
(*                                                                           *)
(* Lean's Integrable / IntegrableOn of a real function on a measurable set   *)
(* is absolutely_real_integrable_on; Set.range f is IMAGE f (:real); the     *)
(* filter nhdsWithin T (Iio T) is atreal T within {t | t < T} and            *)
(* nhdsWithin 0 (Ioi 0) is atreal (&0) within {e | &0 < e}. Division by 0    *)
(* is 0 in both systems.                                                     *)
(* ========================================================================= *)

needs "Multivariate/realanalysis.ml";;

prioritize_real();;

let lean_deriv = new_definition
 `lean_deriv (f:real->real) (x:real) =
    if f real_differentiable atreal x then real_derivative f x else &0`;;

let lean_rpow = new_definition
 `lean_rpow (x:real) (y:real) =
    if x = &0 then (if y = &0 then &1 else &0)
    else if &0 < x then exp(log x * y)
    else exp(log(--x) * y) * cos(y * pi)`;;

let is_greatest = new_definition
 `is_greatest (s:real->bool) (a:real) <=> a IN s /\ !x. x IN s ==> x <= a`;;

let tendsto_at_top = new_definition
 `tendsto_at_top (f:A->real) (l:A net) <=> !b. eventually (\x. b <= f x) l`;;

let lean_integral = new_definition
 `lean_integral (s:real->bool) (f:real->real) =
    if f absolutely_real_integrable_on s then real_integral s f else &0`;;

(* ------------------------------------------------------------------------- *)
(* Basic facts about the conventions.                                        *)
(* ------------------------------------------------------------------------- *)

let LEAN_DERIV = prove
 (`!f f' x. (f has_real_derivative f') (atreal x) ==> lean_deriv f x = f'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[lean_deriv] THEN
  COND_CASES_TAC THENL
   [ASM_MESON_TAC[HAS_REAL_DERIVATIVE_DERIVATIVE];
    ASM_MESON_TAC[real_differentiable]]);;

let LEAN_RPOW_POS = prove
 (`!x y. &0 < x ==> lean_rpow x y = exp(log x * y)`,
  SIMP_TAC[lean_rpow; REAL_LT_IMP_NZ]);;

let LEAN_RPOW_EQ_RPOW = prove
 (`!x y. &0 < x ==> lean_rpow x y = x rpow y`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LEAN_RPOW_POS; rpow] THEN
  AP_TERM_TAC THEN REAL_ARITH_TAC);;

let LEAN_RPOW_POS_LT = prove
 (`!x y. &0 < x ==> &0 < lean_rpow x y`,
  SIMP_TAC[LEAN_RPOW_POS; REAL_EXP_POS_LT]);;

let LEAN_RPOW_NEG_ONE = prove
 (`!x. lean_rpow x (-- &1) = inv x`,
  GEN_TAC THEN REWRITE_TAC[lean_rpow] THEN
  ASM_CASES_TAC `x = &0` THEN
  ASM_REWRITE_TAC[REAL_INV_0; REAL_ARITH `~(-- &1 = &0)`] THEN
  REWRITE_TAC[REAL_MUL_RNEG; REAL_MUL_RID; REAL_MUL_LNEG; REAL_MUL_LID;
              REAL_EXP_NEG; COS_NEG; COS_PI] THEN
  COND_CASES_TAC THENL
   [ASM_SIMP_TAC[EXP_LOG];
    SUBGOAL_THEN `&0 < --x` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[EXP_LOG] THEN REWRITE_TAC[REAL_INV_NEG] THEN
    REAL_ARITH_TAC]);;

let LEAN_INTEGRAL_EQ = prove
 (`!s f i. f absolutely_real_integrable_on s /\ (f has_real_integral i) s
           ==> lean_integral s f = i`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[lean_integral] THEN
  MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN ASM_REWRITE_TAC[]);;

(* Mathlib deriv_comp_sub_const: deriv (fun y => f (y - a)) x =             *)
(* deriv f (x - a).                                                          *)

let HAS_REAL_DERIVATIVE_SHIFT = prove
 (`!f f' a x. (f has_real_derivative f') (atreal (x - a))
              ==> ((\y. f(y - a)) has_real_derivative f') (atreal x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\y:real. y - a`; `f:real->real`; `&1`; `f':real`;
                 `x:real`] REAL_DIFF_CHAIN_ATREAL) THEN
  ASM_REWRITE_TAC[o_DEF; REAL_MUL_RID] THEN DISCH_THEN MATCH_MP_TAC THEN
  REAL_DIFF_TAC THEN REAL_ARITH_TAC);;

let REAL_DIFFERENTIABLE_SHIFT = prove
 (`!f a x. (\y. f(y - a)) real_differentiable atreal x <=>
           f real_differentiable atreal (x - a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[real_differentiable] THEN EQ_TAC THEN
  DISCH_THEN(X_CHOOSE_TAC `f':real`) THEN EXISTS_TAC `f':real` THENL
   [MP_TAC(ISPECL [`\y:real. (f:real->real)(y - a)`; `f':real`; `--a`;
                   `x - a`] HAS_REAL_DERIVATIVE_SHIFT) THEN
    REWRITE_TAC[REAL_ARITH `(x - a) - --a = x`;
                REAL_ARITH `(y - --a) - a = y`; ETA_AX] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_SHIFT THEN ASM_REWRITE_TAC[]]);;

let LEAN_DERIV_SHIFT = prove
 (`!f a x. lean_deriv (\y. f(y - a)) x = lean_deriv f (x - a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[lean_deriv; REAL_DIFFERENTIABLE_SHIFT] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `f':real` o REWRITE_RULE[real_differentiable]) THEN
  MP_TAC(SPECL [`f:real->real`; `f':real`; `a:real`; `x:real`]
    HAS_REAL_DERIVATIVE_SHIFT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP HAS_REAL_DERIVATIVE_DERIVATIVE th]) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_DERIVATIVE THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Differentiability of real functions of a vector variable, in the form     *)
(* (\p. lift(f p)) differentiable at a (Lean: DifferentiableAt of a          *)
(* function on R x R, here on real^2).                                       *)
(* ------------------------------------------------------------------------- *)

let LD_CONST = prove
 (`!c a:real^N. (\p. lift c) differentiable at a`,
  REWRITE_TAC[DIFFERENTIABLE_CONST]);;

let LD_COMPONENT = prove
 (`!i a:real^N. (\p. lift(p$i)) differentiable at a`,
  REWRITE_TAC[DIFFERENTIABLE_LIFT_COMPONENT]);;

let LD_ADD = prove
 (`!f g a:real^N.
        (\p. lift(f p)) differentiable at a /\
        (\p. lift(g p)) differentiable at a
        ==> (\p. lift(f p + g p)) differentiable at a`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_ADD] THEN
  MATCH_MP_TAC DIFFERENTIABLE_ADD THEN ASM_REWRITE_TAC[]);;

let LD_SUB = prove
 (`!f g a:real^N.
        (\p. lift(f p)) differentiable at a /\
        (\p. lift(g p)) differentiable at a
        ==> (\p. lift(f p - g p)) differentiable at a`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_SUB] THEN
  MATCH_MP_TAC DIFFERENTIABLE_SUB THEN ASM_REWRITE_TAC[]);;

let LD_NEG = prove
 (`!f a:real^N.
        (\p. lift(f p)) differentiable at a
        ==> (\p. lift(--(f p))) differentiable at a`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_NEG] THEN
  MATCH_MP_TAC DIFFERENTIABLE_NEG THEN ASM_REWRITE_TAC[]);;

let LD_MUL = prove
 (`!f g a:real^N.
        (\p. lift(f p)) differentiable at a /\
        (\p. lift(g p)) differentiable at a
        ==> (\p. lift(f p * g p)) differentiable at a`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_CMUL] THEN
  MATCH_MP_TAC DIFFERENTIABLE_MUL_AT THEN ASM_REWRITE_TAC[o_DEF]);;

let LD_COMPOSE = prove
 (`!f g a:real^N.
        (\p. lift(f p)) differentiable at a /\
        g real_differentiable atreal (f a)
        ==> (\p. lift(g(f p))) differentiable at a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[REAL_DIFFERENTIABLE_AT] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(\p:real^N. lift(g(f p))) =
                (lift o g o drop) o (\p. lift(f p))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC DIFFERENTIABLE_CHAIN_AT THEN ASM_REWRITE_TAC[]);;

let LD_INV = prove
 (`!f a:real^N.
        (\p. lift(f p)) differentiable at a /\ ~(f a = &0)
        ==> (\p. lift(inv(f p))) differentiable at a`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real^N->real`; `inv:real->real`; `a:real^N`]
    LD_COMPOSE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[real_differentiable] THEN
  EXISTS_TAC `--inv(f(a:real^N) pow 2)` THEN
  ASM_SIMP_TAC[HAS_REAL_DERIVATIVE_INV_BASIC]);;

let LD_DIV = prove
 (`!f g a:real^N.
        (\p. lift(f p)) differentiable at a /\
        (\p. lift(g p)) differentiable at a /\ ~(g a = &0)
        ==> (\p. lift(f p / g p)) differentiable at a`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[real_div] THEN
  MATCH_MP_TAC LD_MUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC LD_INV THEN ASM_REWRITE_TAC[]);;

let LD_POW = prove
 (`!f n a:real^N.
        (\p. lift(f p)) differentiable at a
        ==> (\p. lift(f p pow n)) differentiable at a`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[real_pow; LD_CONST] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LD_MUL THEN ASM_SIMP_TAC[]);;

let LD_LEAN_RPOW = prove
 (`!f y a:real^N.
        (\p. lift(f p)) differentiable at a /\ &0 < f a
        ==> (\p. lift(lean_rpow (f p) y)) differentiable at a`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real^N->real`; `\u. lean_rpow u y`; `a:real^N`]
    LD_COMPOSE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[real_differentiable] THEN
  EXISTS_TAC `inv(f(a:real^N)) * y * exp(log(f a) * y)` THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
  EXISTS_TAC `\u. exp(log u * y)` THEN EXISTS_TAC `f(a:real^N):real` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `u:real` THEN DISCH_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC LEAN_RPOW_POS THEN ASM_REAL_ARITH_TAC;
    REAL_DIFF_TAC THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

(* A tactic for goals (\p. lift(e[p])) differentiable at a, leaving side     *)
(* conditions (nonzero denominators, positive rpow bases).                   *)

let LD_TAC =
  REPEAT(CONJ_TAC ORELSE
         MATCH_MP_TAC LD_ADD ORELSE MATCH_MP_TAC LD_SUB ORELSE
         MATCH_MP_TAC LD_DIV ORELSE MATCH_MP_TAC LD_MUL ORELSE
         MATCH_MP_TAC LD_NEG ORELSE MATCH_MP_TAC LD_POW ORELSE
         MATCH_MP_TAC LD_INV ORELSE MATCH_MP_TAC LD_LEAN_RPOW ORELSE
         MATCH_ACCEPT_TAC LD_CONST ORELSE MATCH_ACCEPT_TAC LD_COMPONENT);;

(* ------------------------------------------------------------------------- *)
(* Real arithmetic helpers.                                                  *)
(* ------------------------------------------------------------------------- *)

let SUM_SQUARES_POS = prove
 (`!x b. &0 < b ==> &0 < x pow 2 + b pow 2`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= a /\ &0 < b ==> &0 < a + b`) THEN
  ASM_SIMP_TAC[REAL_LE_POW_2; REAL_POW_LT]);;

let SUM_SQUARES_NZ = prove
 (`!x b. &0 < b ==> ~(x pow 2 + b pow 2 = &0)`,
  SIMP_TAC[SUM_SQUARES_POS; REAL_LT_IMP_NZ]);;

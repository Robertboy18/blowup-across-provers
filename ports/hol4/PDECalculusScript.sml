(* ========================================================================= *)
(* Calculus notions of Mathlib used by the statements of the two blowup      *)
(* theorems, in the form of their Mathlib definitions:                       *)
(*                                                                           *)
(*   lderiv f x        deriv f x: the derivative of f : R -> R at x where f  *)
(*                     is differentiable, and 0 elsewhere;                   *)
(*   lrpow x y         x ^ y for real exponents (Real.rpow), including 0 ^ y *)
(*                     and the values exp (log x * y) * cos (y * pi) at x < 0;*)
(*   frechet_differentiable_at f p                                           *)
(*                     DifferentiableAt R f p for f : R x R -> R, with the   *)
(*                     sup norm of the product R x R;                        *)
(*   is_greatest s a   IsGreatest s a;                                       *)
(*   tendsto_left_at_top f a      Tendsto f (nhdsWithin a (Iio a)) atTop;    *)
(*   tendsto_right_nhds f a l     Tendsto f (nhdsWithin a (Ioi a)) (nhds l). *)
(*                                                                           *)
(* Differentiability on R x R is proved through the Caratheodory form        *)
(* (carat2): increments that are combinations of the coordinate increments  *)
(* with slopes continuous at the point. It is closed under sums, products    *)
(* and composition with differentiable functions of one variable.           *)
(* ========================================================================= *)

open HolKernel Parse boolLib bossLib;
open realTheory realLib transcTheory limTheory seqTheory pred_setTheory;

val _ = new_theory "PDECalculus";

(* ------------------------------------------------------------------------- *)
(* Definitions                                                               *)
(* ------------------------------------------------------------------------- *)

(* Mathlib's deriv f x for f : R -> R.                                       *)
Definition lderiv_def:
  lderiv (f : real -> real) (x : real) =
    if f differentiable x then (@l. (f diffl l) x) else 0
End

(* Mathlib's Real.rpow x y = x ^ y: 0 ^ 0 = 1 and 0 ^ y = 0 for y <> 0,      *)
(* x ^ y = exp (log x * y) for 0 < x, and x ^ y = exp (log x * y) *          *)
(* cos (y * pi) for x < 0, where Mathlib's log x is log |x|.                 *)
Definition lrpow_def:
  lrpow (x : real) (y : real) =
    if x = 0 then (if y = 0 then 1 else 0)
    else if 0 < x then exp (ln x * y)
    else exp (ln (abs x) * y) * cos (y * pi)
End

(* Mathlib's DifferentiableAt R f p for f : R x R -> R: a linear map         *)
(* (h, k) |-> a * h + b * k with f (p + (h, k)) - f p - (a * h + b * k)       *)
(* = o(||(h, k)||), where ||(h, k)|| = max |h| |k| is the norm of R x R.     *)
Definition frechet_differentiable_at_def:
  frechet_differentiable_at (f : real # real -> real) (p : real # real) <=>
    ?a b. !e. 0 < e ==>
      ?d. 0 < d /\
          !h k. max (abs h) (abs k) < d ==>
                abs (f (FST p + h, SND p + k) - f p - (a * h + b * k)) <=
                e * max (abs h) (abs k)
End

(* Mathlib's IsGreatest s a: a is in s and is an upper bound of s.           *)
Definition is_greatest_def:
  is_greatest (s : real -> bool) (a : real) <=>
    a IN s /\ !b. b IN s ==> b <= a
End

(* Tendsto f (nhdsWithin a (Set.Iio a)) atTop: for every bound B, f t >= B   *)
(* on some interval (l, a).                                                  *)
Definition tendsto_left_at_top_def:
  tendsto_left_at_top (f : real -> real) (a : real) <=>
    !B. ?l. l < a /\ !t. l < t /\ t < a ==> B <= f t
End

(* Tendsto f (nhdsWithin a (Set.Ioi a)) (nhds l): for every e > 0,           *)
(* |f x - l| < e on some interval (a, u).                                    *)
Definition tendsto_right_nhds_def:
  tendsto_right_nhds (f : real -> real) (a : real) (l : real) <=>
    !e. 0 < e ==> ?u. a < u /\ !x. a < x /\ x < u ==> abs (f x - l) < e
End

(* Continuity at p of a function of two real variables, in the sup norm.    *)
Definition cont2_def:
  cont2 (f : real # real -> real) (p : real # real) <=>
    !e. 0 < e ==> ?d. 0 < d /\
      !q. abs (FST q - FST p) < d /\ abs (SND q - SND p) < d ==>
          abs (f q - f p) < e
End

(* Caratheodory form of differentiability at p: the increment of f is a     *)
(* combination of the coordinate increments with slopes continuous at p.    *)
Definition carat2_def:
  carat2 (f : real # real -> real) (p : real # real) <=>
    ?s1 s2. cont2 s1 p /\ cont2 s2 p /\
      !q. f q - f p = s1 q * (FST q - FST p) + s2 q * (SND q - SND p)
End

(* ------------------------------------------------------------------------- *)
(* deriv                                                                     *)
(* ------------------------------------------------------------------------- *)

Theorem lderiv_eq:
  !f l x. (f diffl l) x ==> lderiv f x = l
Proof
  rw[lderiv_def, differentiable]
  >- (SELECT_ELIM_TAC >> metis_tac[DIFF_UNIQ])
  >> metis_tac[]
QED

(* Mathlib's deriv_comp_sub_const, through derivatives and differentiability. *)
Theorem diffl_comp_sub_const:
  !f l a x. (f diffl l) (x - a) ==> ((\y. f (y - a)) diffl l) x
Proof
  rpt strip_tac >>
  `((\y. y - a) diffl 1) x` by (
     mp_tac (Q.SPEC `x` (Diff.DIFF_CONV ``\y:real. y - a``)) >>
     rw[]) >>
  `((\y. f ((\y. y - a) y)) diffl (l * 1)) x` by (irule DIFF_CHAIN >> fs[]) >>
  fs[]
QED

Theorem differentiable_comp_sub_const:
  !f a x. (\y. f (y - a)) differentiable x <=> f differentiable (x - a)
Proof
  rw[differentiable] >> eq_tac >> strip_tac >| [
    qexists_tac `l` >>
    `((\z. (\y. f (y - a)) (z - -a)) diffl l) (x - a)`
      by (irule diffl_comp_sub_const >> fs[REAL_ARITH ``x - a - -a = x:real``]) >>
    `(\z. (\y. f (y - a)) (z - -a)) = f`
      by rw[FUN_EQ_THM, REAL_ARITH ``z - -a - a = z:real``] >>
    fs[],
    qexists_tac `l` >> irule diffl_comp_sub_const >> rw[]]
QED

Theorem lderiv_comp_sub_const:
  !f a x. lderiv (\y. f (y - a)) x = lderiv f (x - a)
Proof
  rpt gen_tac >> Cases_on `f differentiable (x - a)` >| [
    `?l. (f diffl l) (x - a)` by metis_tac[differentiable] >>
    `lderiv f (x - a) = l` by metis_tac[lderiv_eq] >>
    `lderiv (\y. f (y - a)) x = l`
      by (irule lderiv_eq >> irule diffl_comp_sub_const >> rw[]) >>
    rw[],
    `~((\y. f (y - a)) differentiable x)`
      by fs[differentiable_comp_sub_const] >>
    fs[lderiv_def]]
QED

(* A derivative only depends on the function near the point.                 *)
Theorem diffl_local:
  !f g l x d. 0 < d /\ (!y. abs (y - x) < d ==> f y = g y) /\
              (g diffl l) x ==> (f diffl l) x
Proof
  rpt strip_tac >> fs[diffl, LIM] >> rpt strip_tac >>
  first_x_assum drule >> strip_tac >>
  qexists_tac `min d d'` >> rw[REAL_LT_MIN] >>
  `f (x + h) = g (x + h) /\ f x = g x`
    by (conj_tac >> first_x_assum irule >>
        rw[REAL_ARITH ``x + h - x = h:real``, REAL_SUB_REFL, ABS_0]) >>
  fs[]
QED

(* ------------------------------------------------------------------------- *)
(* Continuity of functions of two variables                                  *)
(* ------------------------------------------------------------------------- *)

Theorem cont2_const:
  !c p. cont2 (\q. c) p
Proof
  rw[cont2_def] >> qexists_tac `1` >> rw[]
QED

Theorem cont2_fst:
  !p. cont2 FST p
Proof
  rw[cont2_def] >> qexists_tac `e` >> rw[]
QED

Theorem cont2_snd:
  !p. cont2 SND p
Proof
  rw[cont2_def] >> qexists_tac `e` >> rw[]
QED

Theorem cont2_add:
  !f g p. cont2 f p /\ cont2 g p ==> cont2 (\q. f q + g q) p
Proof
  rw[cont2_def] >>
  first_x_assum (qspec_then `e / 2` mp_tac) >>
  first_x_assum (qspec_then `e / 2` mp_tac) >> rw[REAL_LT_HALF1] >>
  qexists_tac `min d d'` >> rw[REAL_LT_MIN] >>
  first_x_assum drule_all >> first_x_assum drule_all >>
  `abs (f q + g q - (f p + g p)) <= abs (f q - f p) + abs (g q - g p)`
    by (irule REAL_LE_TRANS >> qexists_tac `abs ((f q - f p) + (g q - g p))` >>
        rw[ABS_TRIANGLE] >> REAL_ARITH_TAC) >>
  pop_assum mp_tac >> REAL_ARITH_TAC
QED

Theorem cont2_mul_arith[local]:
  !a b m n u e:real.
    0 <= a /\ 0 <= b /\ 0 <= m /\ 0 <= n /\ a < u /\ b < u /\
    u <= 1 /\ u * (1 + m + n) <= e ==> a * b + m * b + n * a < e
Proof
  rpt strip_tac >>
  `a * b <= a * u /\ m * b <= m * u /\ n * a <= n * u` by (
     rpt conj_tac >> irule REAL_LE_LMUL_IMP >> fs[REAL_LT_IMP_LE]) >>
  `0 < u /\ a < 1` by (
     qpat_x_assum `0 <= a` mp_tac >> qpat_x_assum `a < u` mp_tac >>
     qpat_x_assum `u <= 1` mp_tac >> REAL_ARITH_TAC) >>
  `a * u < 1 * u` by (irule REAL_LT_RMUL_IMP >> fs[]) >>
  rpt (pop_assum mp_tac) >> REAL_ARITH_TAC
QED

Theorem cont2_mul:
  !f g p. cont2 f p /\ cont2 g p ==> cont2 (\q. f q * g q) p
Proof
  rw[cont2_def] >>
  qabbrev_tac `M = 1 + abs (f p) + abs (g p)` >>
  `0 < M` by (qunabbrev_tac `M` >> mp_tac (Q.SPEC `f p` ABS_POS) >>
              mp_tac (Q.SPEC `g p` ABS_POS) >> REAL_ARITH_TAC) >>
  qabbrev_tac `u = min 1 (e / M)` >>
  `0 < u` by (qunabbrev_tac `u` >> rw[REAL_LT_MIN, REAL_LT_DIV]) >>
  `u <= 1` by (qunabbrev_tac `u` >> rewrite_tac[REAL_MIN_LE1]) >>
  `u * M <= e` by (
     irule REAL_LE_TRANS >> qexists_tac `e / M * M` >> conj_tac >| [
       irule REAL_LE_RMUL_IMP >> qunabbrev_tac `u` >>
       rewrite_tac[REAL_MIN_LE2] >> fs[REAL_LT_IMP_LE],
       rw[REAL_DIV_RMUL, REAL_POS_NZ]]) >>
  first_x_assum (qspec_then `u` mp_tac) >>
  first_x_assum (qspec_then `u` mp_tac) >> rw[] >>
  qexists_tac `min d d'` >> rw[REAL_LT_MIN] >>
  `abs (f q - f p) < u /\ abs (g q - g p) < u` by metis_tac[] >>
  `f q * g q - f p * g p =
     (f q - f p) * (g q - g p) + f p * (g q - g p) + g p * (f q - f p)`
    by REAL_ARITH_TAC >>
  pop_assum SUBST1_TAC >>
  irule REAL_LET_TRANS >>
  qexists_tac `abs (f q - f p) * abs (g q - g p) +
               abs (f p) * abs (g q - g p) + abs (g p) * abs (f q - f p)` >>
  conj_tac >| [
    irule cont2_mul_arith >> simp[ABS_POS] >> qexists_tac `u` >>
    fs[Abbr `M`],
    rewrite_tac[GSYM ABS_MUL] >>
    irule REAL_LE_TRANS >>
    qexists_tac `abs ((f q - f p) * (g q - g p) + f p * (g q - g p)) +
                 abs (g p * (f q - f p))` >>
    rewrite_tac[ABS_TRIANGLE, REAL_LE_RADD]]
QED

(* Composition with a function of one variable continuous at the value.     *)
Theorem cont2_compose:
  !f h p. cont2 f p /\ h contl (f p) ==> cont2 (\q. h (f q)) p
Proof
  rw[cont2_def, CONTL_LIM, LIM] >>
  first_x_assum (qspec_then `e` mp_tac) >> rw[] >>
  qpat_x_assum `!e. 0 < e ==> ?d. _ /\ !q. _` (qspec_then `d` mp_tac) >>
  rw[] >> qexists_tac `d'` >> rw[] >>
  Cases_on `f q = f p` >- fs[] >>
  first_x_assum irule >> fs[]
QED

Theorem cont2_neg:
  !f p. cont2 f p ==> cont2 (\q. -f q) p
Proof
  rw[cont2_def] >> first_x_assum drule >> rw[] >>
  qexists_tac `d` >> rw[] >>
  `-f q - -f p = -(f q - f p)` by REAL_ARITH_TAC >>
  pop_assum SUBST1_TAC >> rw[ABS_NEG]
QED

Theorem cont2_sub:
  !f g p. cont2 f p /\ cont2 g p ==> cont2 (\q. f q - g q) p
Proof
  rpt strip_tac >>
  `cont2 (\q. f q + -g q) p`
    by (HO_MATCH_MP_TAC cont2_add >> rw[] >>
        HO_MATCH_MP_TAC cont2_neg >> rw[]) >>
  fs[real_sub]
QED

(* ------------------------------------------------------------------------- *)
(* The Caratheodory form and its closure rules                               *)
(* ------------------------------------------------------------------------- *)

Theorem carat2_cont2:
  !f p. carat2 f p ==> cont2 f p
Proof
  rw[carat2_def] >>
  `f = \q. f p + (s1 q * (FST q - FST p) + s2 q * (SND q - SND p))`
    by (rw[FUN_EQ_THM] >> first_x_assum (qspec_then `q` mp_tac) >>
        REAL_ARITH_TAC) >>
  pop_assum SUBST1_TAC >>
  HO_MATCH_MP_TAC cont2_add >> rw[cont2_const] >>
  HO_MATCH_MP_TAC cont2_add >> rw[] >>
  HO_MATCH_MP_TAC cont2_mul >> rw[] >>
  HO_MATCH_MP_TAC cont2_sub >> rw[cont2_const, cont2_fst, cont2_snd]
QED

Theorem carat2_frechet:
  !f p. carat2 f p ==> frechet_differentiable_at f p
Proof
  rw[carat2_def, frechet_differentiable_at_def] >>
  qexists_tac `s1 p` >> qexists_tac `s2 p` >> rpt strip_tac >>
  fs[cont2_def] >>
  first_x_assum (qspec_then `e / 2` mp_tac) >> impl_tac >- rw[REAL_LT_HALF1] >>
  strip_tac >>
  first_x_assum (qspec_then `e / 2` mp_tac) >> impl_tac >- rw[REAL_LT_HALF1] >>
  strip_tac >>
  qexists_tac `min d d'` >> conj_tac >- rw[REAL_LT_MIN] >>
  rpt strip_tac >>
  `abs h < d /\ abs h < d' /\ abs k < d /\ abs k < d'`
    by fs[REAL_MAX_LT, REAL_LT_MIN] >>
  `FST p + h - FST p = h /\ SND p + k - SND p = k` by REAL_ARITH_TAC >>
  `abs (s1 (FST p + h,SND p + k) - s1 p) < e / 2 /\
   abs (s2 (FST p + h,SND p + k) - s2 p) < e / 2`
    by (conj_tac >> first_x_assum irule >> asm_rewrite_tac[]) >>
  asm_rewrite_tac[] >>
  qmatch_goalsub_abbrev_tac `s1 Q * h + s2 Q * k` >>
  `s1 Q * h + s2 Q * k - (h * s1 p + k * s2 p) =
   (s1 Q - s1 p) * h + (s2 Q - s2 p) * k` by REAL_ARITH_TAC >>
  pop_assum SUBST1_TAC >>
  irule REAL_LE_TRANS >>
  qexists_tac `abs ((s1 Q - s1 p) * h) + abs ((s2 Q - s2 p) * k)` >>
  rewrite_tac[ABS_TRIANGLE, ABS_MUL] >>
  `abs h <= max (abs h) (abs k) /\ abs k <= max (abs h) (abs k)`
    by rw[REAL_LE_MAX] >>
  `abs (s1 Q - s1 p) * abs h <= e / 2 * max (abs h) (abs k) /\
   abs (s2 Q - s2 p) * abs k <= e / 2 * max (abs h) (abs k)`
    by (conj_tac >> irule REAL_LE_MUL2 >> rw[ABS_POS, REAL_LT_IMP_LE]) >>
  `e / 2 * max (abs h) (abs k) + e / 2 * max (abs h) (abs k) =
   e * max (abs h) (abs k)`
    by rewrite_tac[GSYM REAL_ADD_RDISTRIB, REAL_HALF_DOUBLE] >>
  metis_tac[REAL_LE_ADD2]
QED

Theorem carat2_const:
  !c p. carat2 (\q. c) p
Proof
  rw[carat2_def] >> qexists_tac `\q. 0` >> qexists_tac `\q. 0` >>
  rw[cont2_const]
QED

Theorem carat2_fst:
  !p. carat2 FST p
Proof
  rw[carat2_def] >> qexists_tac `\q. 1` >> qexists_tac `\q. 0` >>
  rw[cont2_const]
QED

Theorem carat2_snd:
  !p. carat2 SND p
Proof
  rw[carat2_def] >> qexists_tac `\q. 0` >> qexists_tac `\q. 1` >>
  rw[cont2_const]
QED

Theorem carat2_add:
  !f g p. carat2 f p /\ carat2 g p ==> carat2 (\q. f q + g q) p
Proof
  rw[carat2_def] >>
  qexists_tac `\q. s1 q + s1' q` >> qexists_tac `\q. s2 q + s2' q` >>
  rpt conj_tac >| [
    HO_MATCH_MP_TAC cont2_add >> rw[],
    HO_MATCH_MP_TAC cont2_add >> rw[],
    gen_tac >> BETA_TAC >>
    qpat_x_assum `!q. f q - f p = _` (qspec_then `q` mp_tac) >>
    qpat_x_assum `!q. g q - g p = _` (qspec_then `q` mp_tac) >>
    REAL_ARITH_TAC]
QED

Theorem carat2_neg:
  !f p. carat2 f p ==> carat2 (\q. -f q) p
Proof
  rw[carat2_def] >>
  qexists_tac `\q. -s1 q` >> qexists_tac `\q. -s2 q` >>
  rpt conj_tac >| [
    HO_MATCH_MP_TAC cont2_neg >> rw[],
    HO_MATCH_MP_TAC cont2_neg >> rw[],
    gen_tac >> BETA_TAC >>
    qpat_x_assum `!q. f q - f p = _` (qspec_then `q` mp_tac) >>
    REAL_ARITH_TAC]
QED

Theorem carat2_sub:
  !f g p. carat2 f p /\ carat2 g p ==> carat2 (\q. f q - g q) p
Proof
  rpt strip_tac >>
  `carat2 (\q. f q + -g q) p`
    by (HO_MATCH_MP_TAC carat2_add >> rw[] >>
        HO_MATCH_MP_TAC carat2_neg >> rw[]) >>
  fs[real_sub]
QED

Theorem carat2_mul:
  !f g p. carat2 f p /\ carat2 g p ==> carat2 (\q. f q * g q) p
Proof
  rpt strip_tac >>
  `cont2 g p` by metis_tac[carat2_cont2] >>
  fs[carat2_def] >>
  qexists_tac `\q. s1 q * g q + f p * s1' q` >>
  qexists_tac `\q. s2 q * g q + f p * s2' q` >>
  rpt conj_tac >| [
    HO_MATCH_MP_TAC cont2_add >> conj_tac >>
    HO_MATCH_MP_TAC cont2_mul >> rw[cont2_const],
    HO_MATCH_MP_TAC cont2_add >> conj_tac >>
    HO_MATCH_MP_TAC cont2_mul >> rw[cont2_const],
    gen_tac >> BETA_TAC >>
    qpat_x_assum `!q. f q - f p = _` (qspec_then `q` mp_tac) >>
    qpat_x_assum `!q. g q - g p = _` (qspec_then `q` mp_tac) >>
    rpt strip_tac >>
    `f q * g q - f p * g p = (f q - f p) * g q + f p * (g q - g p)`
      by REAL_ARITH_TAC >>
    pop_assum SUBST1_TAC >> asm_rewrite_tac[] >> REAL_ARITH_TAC]
QED

(* Composition with a function of one variable differentiable at the value. *)
Theorem carat2_compose:
  !f h l p. carat2 f p /\ (h diffl l) (f p) ==> carat2 (\q. h (f q)) p
Proof
  rpt strip_tac >>
  `cont2 f p` by metis_tac[carat2_cont2] >>
  fs[DIFF_CARAT, carat2_def] >>
  qexists_tac `\q. g (f q) * s1 q` >> qexists_tac `\q. g (f q) * s2 q` >>
  rpt conj_tac >| [
    HO_MATCH_MP_TAC cont2_mul >> rw[] >> HO_MATCH_MP_TAC cont2_compose >> rw[],
    HO_MATCH_MP_TAC cont2_mul >> rw[] >> HO_MATCH_MP_TAC cont2_compose >> rw[],
    gen_tac >> BETA_TAC >> asm_rewrite_tac[] >> REAL_ARITH_TAC]
QED

Theorem carat2_inv:
  !f p. carat2 f p /\ f p <> 0 ==> carat2 (\q. inv (f q)) p
Proof
  rpt strip_tac >>
  qspecl_then [`f`, `\x. inv x`, `-(inv (f p) pow 2)`, `p`] mp_tac
    carat2_compose >>
  rw[DIFF_XM1]
QED

Theorem carat2_div:
  !f g p. carat2 f p /\ carat2 g p /\ g p <> 0 ==> carat2 (\q. f q / g q) p
Proof
  rpt strip_tac >>
  `carat2 (\q. f q * inv (g q)) p`
    by (HO_MATCH_MP_TAC carat2_mul >> rw[] >>
        HO_MATCH_MP_TAC carat2_inv >> rw[]) >>
  fs[real_div]
QED

Theorem carat2_pow:
  !n f p. carat2 f p ==> carat2 (\q. f q pow n) p
Proof
  Induct >> rw[pow, carat2_const] >>
  HO_MATCH_MP_TAC carat2_mul >> rw[]
QED

Theorem carat2_snd_compose:
  !h l p. (h diffl l) (SND p) ==> carat2 (\q. h (SND q)) p
Proof
  rpt strip_tac >> HO_MATCH_MP_TAC carat2_compose >> rw[carat2_snd] >>
  metis_tac[]
QED

(* ------------------------------------------------------------------------- *)
(* Real powers                                                               *)
(* ------------------------------------------------------------------------- *)

Theorem contl_pos_near:
  !f x. f contl x /\ 0 < f x ==> ?d. 0 < d /\ !y. abs (y - x) < d ==> 0 < f y
Proof
  rpt strip_tac >>
  qpat_x_assum `f contl x` (mp_tac o REWRITE_RULE [CONTL_LIM, LIM]) >>
  disch_then (qspec_then `f x` mp_tac) >> asm_rewrite_tac[] >> strip_tac >>
  qexists_tac `d` >> asm_rewrite_tac[] >> rpt strip_tac >>
  Cases_on `y = x` >- asm_rewrite_tac[] >>
  `0 < abs (y - x)`
    by (rewrite_tac[GSYM ABS_NZ, REAL_SUB_0] >> asm_rewrite_tac[]) >>
  `abs (f y - f x) < f x` by metis_tac[] >>
  pop_assum mp_tac >> REAL_ARITH_TAC
QED

Theorem lrpow_of_pos:
  !x y. 0 < x ==> lrpow x y = exp (ln x * y)
Proof
  rpt strip_tac >> `x <> 0` by (pop_assum mp_tac >> REAL_ARITH_TAC) >>
  asm_rewrite_tac[lrpow_def]
QED

Theorem lrpow_pos:
  !x y. 0 < x ==> 0 < lrpow x y
Proof
  rpt strip_tac >> drule lrpow_of_pos >>
  disch_then (fn th => rewrite_tac[th]) >> rewrite_tac[EXP_POS_LT]
QED

(* Real.rpow_neg_one: x ^ (-1) = x⁻¹ for every real x.                       *)
Theorem lrpow_neg_one:
  !x. lrpow x (-1) = inv x
Proof
  gen_tac >> Cases_on `x = 0`
  >- asm_rewrite_tac[lrpow_def, REAL_INV_0, REAL_ARITH ``-1 <> 0:real``] >>
  Cases_on `0 < x`
  >- (asm_rewrite_tac[lrpow_def] >>
      rewrite_tac[GSYM REAL_NEG_MINUS1, REAL_MUL_RNEG, REAL_MUL_RID, EXP_NEG] >>
      metis_tac[EXP_LN]) >>
  `x < 0` by (pop_assum mp_tac >> pop_assum mp_tac >> REAL_ARITH_TAC) >>
  `0 < -x` by (pop_assum mp_tac >> REAL_ARITH_TAC) >>
  `abs x = -x` by (qpat_x_assum `x < 0` mp_tac >> REAL_ARITH_TAC) >>
  asm_rewrite_tac[lrpow_def] >>
  rewrite_tac[GSYM REAL_NEG_MINUS1, REAL_MUL_RNEG, REAL_MUL_RID, REAL_MUL_LNEG,
              REAL_MUL_LID, EXP_NEG, COS_NEG, COS_PI] >>
  `exp (ln (-x)) = -x` by metis_tac[EXP_LN] >>
  simp[REAL_NEG_INV]
QED

Theorem lrpow_third_pow_three:
  !s. 0 < s ==> lrpow s (1 / 3) pow 3 = s
Proof
  rpt strip_tac >> drule lrpow_of_pos >>
  disch_then (fn th => rewrite_tac[th]) >> rewrite_tac[GSYM EXP_N] >>
  `&3 * (ln s * (1 / 3)) = ln s` by REAL_ARITH_TAC >>
  pop_assum SUBST1_TAC >> metis_tac[EXP_LN]
QED

Theorem lrpow_mul:
  !a b y. 0 < a /\ 0 < b ==> lrpow (a * b) y = lrpow a y * lrpow b y
Proof
  rpt strip_tac >> `0 < a * b` by metis_tac[REAL_LT_MUL] >>
  rw[lrpow_of_pos, LN_MUL, REAL_ADD_RDISTRIB, REAL_ADD_LDISTRIB, EXP_ADD]
QED

(* The chain rule for s t ^ y at a point where s is positive.               *)
Theorem lrpow_diffl:
  !s l x y. (s diffl l) x /\ 0 < s x ==>
            ((\t. lrpow (s t) y) diffl (lrpow (s x) y * (y * (inv (s x) * l)))) x
Proof
  rpt strip_tac >>
  `s contl x` by metis_tac[DIFF_CONT] >>
  `?d. 0 < d /\ !t. abs (t - x) < d ==> 0 < s t` by metis_tac[contl_pos_near] >>
  `((\t. ln (s t)) diffl (inv (s x) * l)) x` by metis_tac[DIFF_LN_COMPOSITE] >>
  `((\t. y * (\t. ln (s t)) t) diffl (y * (inv (s x) * l))) x`
    by (irule DIFF_CMUL >> asm_rewrite_tac[]) >>
  pop_assum (mp_tac o BETA_RULE) >> strip_tac >>
  `((\t. exp ((\t. y * ln (s t)) t)) diffl
      (exp ((\t. y * ln (s t)) x) * (y * (inv (s x) * l)))) x`
    by (irule DIFF_CHAIN >> asm_rewrite_tac[DIFF_EXP]) >>
  pop_assum (mp_tac o BETA_RULE) >> strip_tac >>
  irule diffl_local >>
  qexists_tac `d` >> qexists_tac `\t. exp (y * ln (s t))` >>
  asm_rewrite_tac[] >> BETA_TAC >> conj_tac >| [
    rpt strip_tac >> `0 < s y'` by metis_tac[] >>
    drule lrpow_of_pos >> disch_then (fn th => rewrite_tac[th]) >>
    rewrite_tac[Once REAL_MUL_COMM],
    qpat_x_assum `0 < s x` (fn th => rewrite_tac[MATCH_MP lrpow_of_pos th]) >>
    `ln (s x) * y = y * ln (s x)` by MATCH_ACCEPT_TAC REAL_MUL_COMM >>
    asm_rewrite_tac[]]
QED

(* For a negative exponent, s ^ y tends to +oo as s tends to 0 from above.  *)
Theorem lrpow_neg_large:
  !y B. y < 0 ==> ?d. 0 < d /\ !s. 0 < s /\ s < d ==> B <= lrpow s y
Proof
  rpt strip_tac >>
  qabbrev_tac `M = max B 1` >>
  `B <= M /\ 1 <= M` by rw[Abbr `M`, REAL_LE_MAX, REAL_LE_REFL] >>
  `0 < M` by (pop_assum mp_tac >> REAL_ARITH_TAC) >>
  qexists_tac `exp (ln M / y)` >> rewrite_tac[EXP_POS_LT] >> rpt strip_tac >>
  `ln s < ln M / y` by metis_tac[LN_MONO_LT, LN_EXP, EXP_POS_LT] >>
  `y <> 0` by (qpat_x_assum `y < 0` mp_tac >> REAL_ARITH_TAC) >>
  `ln M / y * y = ln M` by metis_tac[REAL_DIV_RMUL] >>
  `0 < (ln M / y - ln s) * -y`
    by (irule REAL_LT_MUL >> rewrite_tac[REAL_SUB_LT, REAL_NEG_GT0] >>
        asm_rewrite_tac[]) >>
  `ln M < ln s * y` by (
     qpat_x_assum `0 < (_ - _) * -y` mp_tac >>
     qpat_x_assum `ln M / y * y = ln M` mp_tac >> REAL_ARITH_TAC) >>
  `exp (ln M) < exp (ln s * y)` by asm_rewrite_tac[EXP_MONO_LT] >>
  `exp (ln M) = M` by metis_tac[EXP_LN] >>
  `lrpow s y = exp (ln s * y)` by metis_tac[lrpow_of_pos] >>
  qpat_x_assum `lrpow s y = _` SUBST1_TAC >>
  qpat_x_assum `exp (ln M) = M` (fn th =>
    qpat_x_assum `exp (ln M) < _` (mp_tac o REWRITE_RULE [th])) >>
  qpat_x_assum `B <= M` mp_tac >> REAL_ARITH_TAC
QED

val _ = export_theory ();

(* ========================================================================= *)
(* Integrals over R in the sense of Mathlib, and improper integrals from     *)
(* antiderivatives.                                                          *)
(*                                                                           *)
(*   lintegrable f   MeasureTheory.Integrable f volume for f : R -> R: f is  *)
(*                   a.e. equal to a Borel function integrable for lborel;   *)
(*   lint f          the Bochner integral of f over R: the integral of such  *)
(*                   a Borel function, and 0 when f is not integrable.       *)
(*                                                                           *)
(* The integrals are computed by the gauge integral: if G' = g everywhere    *)
(* (or on a half-line) and G has limits at +-infinity, then g has the        *)
(* improper gauge integral given by these limits; for Borel functions that   *)
(* are absolutely integrable this is the Lebesgue integral                   *)
(* (lebesgue_eq_gauge_integral). Limits at +-infinity: of q (1 / t) for q    *)
(* continuous at 0, of translates, and of the arctangent.                    *)
(* ========================================================================= *)

open HolKernel Parse boolLib bossLib;
open realTheory realLib transcTheory limTheory pred_setTheory extrealTheory
     measureTheory borelTheory real_borelTheory lebesgueTheory
     sigma_algebraTheory lebesgue_measureTheory real_sigmaTheory
     real_topologyTheory derivativeTheory integrationTheory netsTheory
     PDECalculusTheory PDEFourierL2Theory PDEComplexIntTheory;

val _ = new_theory "PDEImproper";

(* ------------------------------------------------------------------------- *)
(* Mathlib integrability and the Bochner integral over R                     *)
(* ------------------------------------------------------------------------- *)

(* MeasureTheory.Integrable f volume: f is a.e. equal to a Borel function   *)
(* with a finite Lebesgue integral of |f| (AEStronglyMeasurable and          *)
(* HasFiniteIntegral).                                                       *)
Definition lintegrable_def:
  lintegrable (f : real -> real) <=>
    ?g. rintegrable g /\ AE x::lborel. f x = g x
End

(* The Bochner integral over R: the Lebesgue integral of any integrable     *)
(* Borel function a.e. equal to f, and 0 if f is not integrable.             *)
Definition lint_def:
  lint (f : real -> real) =
    if lintegrable f then rint (@g. rintegrable g /\ AE x::lborel. f x = g x)
    else 0
End

Theorem lint_eq:
  !f g. rintegrable g /\ (AE x::lborel. f x = g x) ==>
        lintegrable f /\ lint f = rint g
Proof
  rpt gen_tac >> strip_tac >>
  `lintegrable f` by (rw[lintegrable_def] >> metis_tac[]) >>
  asm_rewrite_tac[lint_def] >> SELECT_ELIM_TAC >> conj_tac
  >- metis_tac[] >>
  qx_gen_tac `h` >> strip_tac >> MATCH_MP_TAC rint_cong_AE >>
  `measure_space lborel` by rewrite_tac[measure_space_lborel] >>
  `AE y::lborel. f y = h y /\ f y = g y`
    by (HO_MATCH_MP_TAC AE_INTER >> asm_rewrite_tac[]) >>
  HO_MATCH_MP_TAC AE_subset >> qexists_tac `\y. f y = h y /\ f y = g y` >>
  BETA_TAC >> asm_rewrite_tac[] >> rpt strip_tac >> metis_tac[]
QED

Theorem lint_rint:
  !f. rintegrable f ==> lintegrable f /\ lint f = rint f
Proof
  gen_tac >> disch_tac >> MATCH_MP_TAC lint_eq >> asm_rewrite_tac[] >>
  MATCH_ACCEPT_TAC (MATCH_MP AE_T measure_space_lborel)
QED

Theorem lint_cmul:
  !f c. lintegrable f ==>
        lintegrable (\x. c * f x) /\ lint (\x. c * f x) = c * lint f
Proof
  rpt gen_tac >> rewrite_tac[Once lintegrable_def] >> strip_tac >>
  `rintegrable (\x. c * g x) /\ rint (\x. c * g x) = c * rint g`
    by metis_tac[rint_cmul] >>
  `AE x::lborel. (\x. c * f x) x = (\x. c * g x) x`
    by (HO_MATCH_MP_TAC AE_subset >> qexists_tac `\x. f x = g x` >>
        BETA_TAC >> rw[]) >>
  `lintegrable (\x. c * f x) /\ lint (\x. c * f x) = rint (\x. c * g x)`
    by (MATCH_MP_TAC lint_eq >> fs[]) >>
  `lintegrable f /\ lint f = rint g` by (MATCH_MP_TAC lint_eq >> fs[]) >>
  fs[]
QED

(* ------------------------------------------------------------------------- *)
(* Gauge integrals and the Lebesgue integral                                 *)
(* ------------------------------------------------------------------------- *)

Theorem contl_borel:
  !f. (!x. f contl x) ==> f IN borel_measurable borel
Proof
  rpt strip_tac >> MATCH_MP_TAC in_borel_measurable_continuous_on >>
  MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON >>
  fs[contl_eq_continuous_at]
QED

Theorem rint_has_integral:
  !f v. f IN borel_measurable borel /\ f absolutely_integrable_on UNIV /\
        (f has_integral v) UNIV ==> rintegrable f /\ rint f = v
Proof
  rpt gen_tac >> strip_tac >>
  `integrable lborel (Normal o f)`
    by metis_tac[lebesgue_eq_gauge_integrable] >>
  `rintegrable f` by asm_rewrite_tac[rintegrable_def] >>
  asm_rewrite_tac[] >>
  `lebesgue$integral lborel (Normal o f) = Normal (integral UNIV f)`
    by metis_tac[lebesgue_eq_gauge_integral] >>
  `integral UNIV f = v` by metis_tac[INTEGRAL_UNIQUE] >>
  MATCH_MP_TAC rint_eq >> metis_tac[]
QED

Theorem rint_has_integral_pos:
  !f v. f IN borel_measurable borel /\ (!x. 0 <= f x) /\
        (f has_integral v) UNIV ==> rintegrable f /\ rint f = v
Proof
  rpt gen_tac >> strip_tac >> MATCH_MP_TAC rint_has_integral >>
  asm_rewrite_tac[] >> MATCH_MP_TAC NONNEGATIVE_ABSOLUTELY_INTEGRABLE >>
  asm_rewrite_tac[] >> metis_tac[integrable_on]
QED

Theorem rint_has_integral_bound:
  !f g v w. f IN borel_measurable borel /\ (!x. abs (f x) <= g x) /\
            (g has_integral w) UNIV /\ (f has_integral v) UNIV ==>
            rintegrable f /\ rint f = v
Proof
  rpt gen_tac >> strip_tac >> MATCH_MP_TAC rint_has_integral >>
  asm_rewrite_tac[] >> MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_INTEGRABLE_BOUND >>
  qexists_tac `g` >> asm_rewrite_tac[] >> metis_tac[integrable_on]
QED

Theorem lint_has_integral_pos:
  !f v. f IN borel_measurable borel /\ (!x. 0 <= f x) /\
        (f has_integral v) UNIV ==> lintegrable f /\ lint f = v
Proof
  rpt gen_tac >> strip_tac >>
  `rintegrable f /\ rint f = v` by metis_tac[rint_has_integral_pos] >>
  metis_tac[lint_rint]
QED

Theorem lint_has_integral_bound:
  !f g v w. f IN borel_measurable borel /\ (!x. abs (f x) <= g x) /\
            (g has_integral w) UNIV /\ (f has_integral v) UNIV ==>
            lintegrable f /\ lint f = v
Proof
  rpt gen_tac >> strip_tac >>
  `rintegrable f /\ rint f = v` by metis_tac[rint_has_integral_bound] >>
  metis_tac[lint_rint]
QED

(* ------------------------------------------------------------------------- *)
(* Improper gauge integrals from antiderivatives                             *)
(* ------------------------------------------------------------------------- *)

Theorem has_integral_diffl:
  !g G a b. a <= b /\ (!x. a <= x /\ x <= b ==> (G diffl g x) x) ==>
            (g has_integral (G b - G a)) (interval [a,b])
Proof
  rpt strip_tac >> MATCH_MP_TAC FUNDAMENTAL_THEOREM_OF_CALCULUS >>
  rw[IN_INTERVAL] >> MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_AT_WITHIN >>
  fs[GSYM diffl_has_vector_derivative]
QED

Theorem has_integral_univ_lim:
  !h H Lp Lm.
    (!a b. a <= b ==> (h has_integral (H b - H a)) (interval [a,b])) /\
    (H --> Lp) at_posinfinity /\ (H --> Lm) at_neginfinity ==>
    (h has_integral (Lp - Lm)) UNIV
Proof
  rpt gen_tac >> strip_tac >>
  rewrite_tac[Once HAS_INTEGRAL_ALT, IN_UNIV] >> BETA_TAC >>
  rewrite_tac[ETA_AX] >> conj_tac
  >- (rpt gen_tac >> Cases_on `a <= b`
      >- (rewrite_tac[integrable_on] >> metis_tac[]) >>
      `interval [a,b] = {}` by metis_tac[INTERVAL_EQ_EMPTY, real_lt] >>
      rw[integrable_on] >> metis_tac[HAS_INTEGRAL_EMPTY]) >>
  rpt strip_tac >>
  `0 < e / 2` by (pop_assum mp_tac >> REAL_ARITH_TAC) >>
  qpat_x_assum `(H --> Lp) _` mp_tac >> qpat_x_assum `(H --> Lm) _` mp_tac >>
  rewrite_tac[LIM_AT_POSINFINITY, LIM_AT_NEGINFINITY, metricTheory.dist,
              real_ge] >>
  rpt strip_tac >>
  qpat_x_assum `!e. 0 < e ==> ?b. !x. b <= x ==> _`
    (qspec_then `e / 2` mp_tac) >> asm_rewrite_tac[] >>
  disch_then (qx_choose_then `b1` assume_tac) >>
  qpat_x_assum `!e. 0 < e ==> ?b. !x. x <= b ==> _`
    (qspec_then `e / 2` mp_tac) >> asm_rewrite_tac[] >>
  disch_then (qx_choose_then `b2` assume_tac) >>
  qexists_tac `abs b1 + abs b2 + 1` >> conj_tac
  >- REAL_ARITH_TAC >>
  rpt gen_tac >>
  rewrite_tac[BALL, SUBSET_INTERVAL, REAL_SUB_LZERO, REAL_ADD_LID] >>
  strip_tac >>
  `a <= -(abs b1 + abs b2 + 1) /\ abs b1 + abs b2 + 1 <= b`
    by (first_x_assum MATCH_MP_TAC >> REAL_ARITH_TAC) >>
  `a <= b` by (ntac 2 (pop_assum mp_tac) >> REAL_ARITH_TAC) >>
  `integral (interval [a,b]) h = H b - H a` by metis_tac[INTEGRAL_UNIQUE] >>
  pop_assum SUBST1_TAC >>
  `abs (H b - Lp) < e / 2`
    by (first_x_assum MATCH_MP_TAC >> ntac 2 (pop_assum mp_tac) >>
        REAL_ARITH_TAC) >>
  `abs (H a - Lm) < e / 2`
    by (first_x_assum MATCH_MP_TAC >> ntac 4 (pop_assum mp_tac) >>
        REAL_ARITH_TAC) >>
  ntac 2 (pop_assum mp_tac) >> REAL_ARITH_TAC
QED

Theorem has_integral_univ:
  !g G Lp Lm. (!x. (G diffl g x) x) /\
              (G --> Lp) at_posinfinity /\ (G --> Lm) at_neginfinity ==>
              (g has_integral (Lp - Lm)) UNIV
Proof
  rpt strip_tac >> MATCH_MP_TAC has_integral_univ_lim >>
  qexists_tac `G` >> rw[] >> MATCH_MP_TAC has_integral_diffl >> rw[]
QED

Theorem has_integral_right_zero[local]:
  !g c a b. b <= c ==>
    ((\x. if c < x then g x else 0) has_integral 0) (interval [a,b])
Proof
  rpt strip_tac >> MATCH_MP_TAC HAS_INTEGRAL_EQ >>
  qexists_tac `\x. 0` >> rewrite_tac[HAS_INTEGRAL_0, IN_INTERVAL] >>
  rpt strip_tac >> BETA_TAC >>
  `~(c < x)` by (ntac 2 (pop_assum mp_tac) >>
                 qpat_x_assum `b <= c` mp_tac >> REAL_ARITH_TAC) >>
  asm_rewrite_tac[]
QED

Theorem has_integral_right_diffl[local]:
  !g G c a b. c <= a /\ a <= b /\ (!x. c <= x ==> (G diffl g x) x) ==>
    ((\x. if c < x then g x else 0) has_integral (G b - G a)) (interval [a,b])
Proof
  rpt strip_tac >> MATCH_MP_TAC HAS_INTEGRAL_SPIKE >>
  qexistsl_tac [`g`, `{c}`] >> rewrite_tac[NEGLIGIBLE_SING] >> conj_tac
  >- (rewrite_tac[IN_DIFF, IN_INTERVAL, IN_SING] >> rpt strip_tac >>
      BETA_TAC >>
      `c < x` by (ntac 3 (pop_assum mp_tac) >>
                  qpat_x_assum `c <= a` mp_tac >> REAL_ARITH_TAC) >>
      asm_rewrite_tac[]) >>
  MATCH_MP_TAC has_integral_diffl >> asm_rewrite_tac[] >> rpt strip_tac >>
  first_x_assum MATCH_MP_TAC >> ntac 2 (pop_assum mp_tac) >>
  qpat_x_assum `c <= a` mp_tac >> REAL_ARITH_TAC
QED

Theorem has_integral_right_interval[local]:
  !g G c a b. a <= b /\ (!x. c <= x ==> (G diffl g x) x) ==>
    ((\x. if c < x then g x else 0) has_integral
       (G (max b c) - G (max a c))) (interval [a,b])
Proof
  rpt strip_tac >> Cases_on `b <= c`
  >- (`max b c = c /\ max a c = c` by REAL_ASM_ARITH_TAC >>
      asm_rewrite_tac[REAL_SUB_REFL] >>
      MATCH_MP_TAC has_integral_right_zero >> asm_rewrite_tac[]) >>
  Cases_on `c <= a`
  >- (`max b c = b /\ max a c = a` by REAL_ASM_ARITH_TAC >>
      asm_rewrite_tac[] >>
      MATCH_MP_TAC has_integral_right_diffl >> asm_rewrite_tac[]) >>
  `max b c = b /\ max a c = c` by REAL_ASM_ARITH_TAC >>
  asm_rewrite_tac[] >>
  `G b - G c = 0 + (G b - G c)` by REAL_ARITH_TAC >> pop_assum SUBST1_TAC >>
  MATCH_MP_TAC HAS_INTEGRAL_COMBINE >> qexists_tac `c` >> rpt conj_tac
  >- REAL_ASM_ARITH_TAC
  >- REAL_ASM_ARITH_TAC
  >- (MATCH_MP_TAC has_integral_right_zero >> REAL_ARITH_TAC) >>
  MATCH_MP_TAC has_integral_right_diffl >> asm_rewrite_tac[REAL_LE_REFL] >>
  REAL_ASM_ARITH_TAC
QED

Theorem has_integral_right_half:
  !g G c Lp. (!x. c <= x ==> (G diffl g x) x) /\ (G --> Lp) at_posinfinity ==>
    ((\x. if c < x then g x else 0) has_integral (Lp - G c)) UNIV
Proof
  rpt strip_tac >> MATCH_MP_TAC has_integral_univ_lim >>
  qexists_tac `\x. G (max x c)` >> BETA_TAC >> rpt conj_tac
  >- (rpt strip_tac >> MATCH_MP_TAC has_integral_right_interval >>
      asm_rewrite_tac[])
  >- (MATCH_MP_TAC LIM_TRANSFORM_EVENTUALLY >> qexists_tac `G` >>
      asm_rewrite_tac[EVENTUALLY_AT_POSINFINITY] >> qexists_tac `c` >>
      rpt strip_tac >> BETA_TAC >> `max x c = x` by REAL_ASM_ARITH_TAC >>
      asm_rewrite_tac[]) >>
  MATCH_MP_TAC LIM_TRANSFORM_EVENTUALLY >> qexists_tac `\x. G c` >>
  rewrite_tac[LIM_CONST, EVENTUALLY_AT_NEGINFINITY] >> qexists_tac `c` >>
  rpt strip_tac >> BETA_TAC >> `max x c = c` by REAL_ASM_ARITH_TAC >>
  asm_rewrite_tac[]
QED

Theorem has_integral_left_zero[local]:
  !g c a b. c <= a ==>
    ((\x. if x < c then g x else 0) has_integral 0) (interval [a,b])
Proof
  rpt strip_tac >> MATCH_MP_TAC HAS_INTEGRAL_EQ >>
  qexists_tac `\x. 0` >> rewrite_tac[HAS_INTEGRAL_0, IN_INTERVAL] >>
  rpt strip_tac >> BETA_TAC >>
  `~(x < c)` by REAL_ASM_ARITH_TAC >> asm_rewrite_tac[]
QED

Theorem has_integral_left_diffl[local]:
  !g G c a b. b <= c /\ a <= b /\ (!x. x <= c ==> (G diffl g x) x) ==>
    ((\x. if x < c then g x else 0) has_integral (G b - G a)) (interval [a,b])
Proof
  rpt strip_tac >> MATCH_MP_TAC HAS_INTEGRAL_SPIKE >>
  qexistsl_tac [`g`, `{c}`] >> rewrite_tac[NEGLIGIBLE_SING] >> conj_tac
  >- (rewrite_tac[IN_DIFF, IN_INTERVAL, IN_SING] >> rpt strip_tac >>
      BETA_TAC >> `x < c` by REAL_ASM_ARITH_TAC >> asm_rewrite_tac[]) >>
  MATCH_MP_TAC has_integral_diffl >> asm_rewrite_tac[] >> rpt strip_tac >>
  first_x_assum MATCH_MP_TAC >> REAL_ASM_ARITH_TAC
QED

Theorem has_integral_left_interval[local]:
  !g G c a b. a <= b /\ (!x. x <= c ==> (G diffl g x) x) ==>
    ((\x. if x < c then g x else 0) has_integral
       (G (min b c) - G (min a c))) (interval [a,b])
Proof
  rpt strip_tac >> Cases_on `c <= a`
  >- (`min b c = c /\ min a c = c` by REAL_ASM_ARITH_TAC >>
      asm_rewrite_tac[REAL_SUB_REFL] >>
      MATCH_MP_TAC has_integral_left_zero >> asm_rewrite_tac[]) >>
  Cases_on `b <= c`
  >- (`min b c = b /\ min a c = a` by REAL_ASM_ARITH_TAC >>
      asm_rewrite_tac[] >>
      MATCH_MP_TAC has_integral_left_diffl >> asm_rewrite_tac[]) >>
  `min b c = c /\ min a c = a` by REAL_ASM_ARITH_TAC >>
  asm_rewrite_tac[] >>
  `G c - G a = (G c - G a) + 0` by REAL_ARITH_TAC >> pop_assum SUBST1_TAC >>
  MATCH_MP_TAC HAS_INTEGRAL_COMBINE >> qexists_tac `c` >> rpt conj_tac
  >- REAL_ASM_ARITH_TAC
  >- REAL_ASM_ARITH_TAC
  >- (MATCH_MP_TAC has_integral_left_diffl >> asm_rewrite_tac[REAL_LE_REFL] >>
      REAL_ASM_ARITH_TAC) >>
  MATCH_MP_TAC has_integral_left_zero >> REAL_ARITH_TAC
QED

Theorem has_integral_left_half:
  !g G c Lm. (!x. x <= c ==> (G diffl g x) x) /\ (G --> Lm) at_neginfinity ==>
    ((\x. if x < c then g x else 0) has_integral (G c - Lm)) UNIV
Proof
  rpt strip_tac >> MATCH_MP_TAC has_integral_univ_lim >>
  qexists_tac `\x. G (min x c)` >> BETA_TAC >> rpt conj_tac
  >- (rpt strip_tac >> MATCH_MP_TAC has_integral_left_interval >>
      asm_rewrite_tac[])
  >- (MATCH_MP_TAC LIM_TRANSFORM_EVENTUALLY >> qexists_tac `\x. G c` >>
      rewrite_tac[LIM_CONST, EVENTUALLY_AT_POSINFINITY] >> qexists_tac `c` >>
      rpt strip_tac >> BETA_TAC >> `min x c = c` by REAL_ASM_ARITH_TAC >>
      asm_rewrite_tac[]) >>
  MATCH_MP_TAC LIM_TRANSFORM_EVENTUALLY >> qexists_tac `G` >>
  asm_rewrite_tac[EVENTUALLY_AT_NEGINFINITY] >> qexists_tac `c` >>
  rpt strip_tac >> BETA_TAC >> `min x c = x` by REAL_ASM_ARITH_TAC >>
  asm_rewrite_tac[]
QED

Theorem lint_antideriv_pos:
  !g G Lp Lm. (!t. (G diffl g t) t) /\ (!t. 0 <= g t) /\ (!t. g contl t) /\
              (G --> Lp) at_posinfinity /\ (G --> Lm) at_neginfinity ==>
              lintegrable g /\ lint g = Lp - Lm
Proof
  rpt gen_tac >> strip_tac >> MATCH_MP_TAC lint_has_integral_pos >>
  rpt conj_tac
  >- (MATCH_MP_TAC contl_borel >> asm_rewrite_tac[])
  >- asm_rewrite_tac[] >>
  MATCH_MP_TAC has_integral_univ >> qexists_tac `G` >> asm_rewrite_tac[]
QED

(* ------------------------------------------------------------------------- *)
(* Limits at +-infinity                                                      *)
(* ------------------------------------------------------------------------- *)

Theorem contl_eps:
  !f x. f contl x ==>
        !e. 0 < e ==> ?d. 0 < d /\ !y. abs (y - x) < d ==> abs (f y - f x) < e
Proof
  rewrite_tac[contl, limTheory.LIM, REAL_SUB_RZERO] >> BETA_TAC >>
  rpt strip_tac >> first_x_assum (qspec_then `e` mp_tac) >>
  asm_rewrite_tac[] >> disch_then (qx_choose_then `d` strip_assume_tac) >>
  qexists_tac `d` >> asm_rewrite_tac[] >> rpt strip_tac >>
  Cases_on `y = x` >- asm_rewrite_tac[REAL_SUB_REFL, ABS_0] >>
  first_x_assum (qspec_then `y - x` mp_tac) >>
  rewrite_tac[REAL_ARITH ``x + (y - x) = y:real``] >>
  disch_then MATCH_MP_TAC >> asm_rewrite_tac[] >>
  qpat_x_assum `~(y = x)` mp_tac >> REAL_ARITH_TAC
QED

Theorem abs_inv_lt[local]:
  !d x : real. 0 < d /\ inv d < abs x ==> abs (inv x) < d
Proof
  rpt strip_tac >>
  `0 < inv d` by metis_tac[REAL_LT_INV_EQ] >>
  `x <> 0` by (ntac 2 (pop_assum mp_tac) >> REAL_ARITH_TAC) >>
  `abs (inv x) = inv (abs x)` by metis_tac[ABS_INV] >>
  pop_assum SUBST1_TAC >>
  `d <> 0` by (qpat_x_assum `0 < d` mp_tac >> REAL_ARITH_TAC) >>
  `inv (inv d) = d` by metis_tac[REAL_INVINV] >>
  metis_tac[REAL_LT_INV]
QED

Theorem lim_inf_inv:
  !q h l. q contl 0 /\ q 0 = l /\ (!t. t <> 0 ==> h t = q (inv t)) ==>
          (h --> l) at_posinfinity /\ (h --> l) at_neginfinity
Proof
  rpt gen_tac >> strip_tac >>
  rewrite_tac[LIM_AT_POSINFINITY, LIM_AT_NEGINFINITY, metricTheory.dist,
              real_ge] >>
  `!e. 0 < e ==> ?d. 0 < d /\ !y. abs y < d ==> abs (q y - l) < e`
    by (rpt strip_tac >>
        qpat_x_assum `q contl 0` (fn th => mp_tac (MATCH_MP contl_eps th)) >>
        disch_then (qspec_then `e` mp_tac) >> asm_rewrite_tac[REAL_SUB_RZERO] >>
        qpat_x_assum `q 0 = l` (fn th => rewrite_tac[th])) >>
  conj_tac >> rpt strip_tac >>
  first_x_assum (qspec_then `e` mp_tac) >> asm_rewrite_tac[] >>
  disch_then (qx_choose_then `d` strip_assume_tac) >>
  `0 < inv d` by metis_tac[REAL_LT_INV_EQ]
  >- (qexists_tac `inv d + 1` >> rpt strip_tac >>
      `inv d < abs x` by (ntac 2 (pop_assum mp_tac) >> REAL_ARITH_TAC) >>
      `x <> 0` by (ntac 3 (pop_assum mp_tac) >> REAL_ARITH_TAC) >>
      `h x = q (inv x)` by metis_tac[] >> pop_assum SUBST1_TAC >>
      qpat_x_assum `!y. abs y < d ==> _` MATCH_MP_TAC >>
      metis_tac[abs_inv_lt]) >>
  qexists_tac `-(inv d + 1)` >> rpt strip_tac >>
  `inv d < abs x` by (ntac 2 (pop_assum mp_tac) >> REAL_ARITH_TAC) >>
  `x <> 0` by (ntac 3 (pop_assum mp_tac) >> REAL_ARITH_TAC) >>
  `h x = q (inv x)` by metis_tac[] >> pop_assum SUBST1_TAC >>
  qpat_x_assum `!y. abs y < d ==> _` MATCH_MP_TAC >>
  metis_tac[abs_inv_lt]
QED

Theorem lim_translate:
  !(h : real -> real) l (c : real).
          ((h --> l) at_posinfinity ==>
           ((\t. h (t - c)) --> l) at_posinfinity) /\
          ((h --> l) at_neginfinity ==>
           ((\t. h (t - c)) --> l) at_neginfinity)
Proof
  rewrite_tac[LIM_AT_POSINFINITY, LIM_AT_NEGINFINITY, real_ge] >>
  BETA_TAC >> rpt strip_tac >>
  first_x_assum (qspec_then `e` mp_tac) >> asm_rewrite_tac[] >>
  disch_then (qx_choose_then `B` assume_tac) >>
  qexists_tac `B + c` >> rpt strip_tac >>
  first_x_assum MATCH_MP_TAC >> pop_assum mp_tac >> REAL_ARITH_TAC
QED

Theorem lim_lin3:
  !net (f1 : 'a -> real) (f2 : 'a -> real) (f3 : 'a -> real) l1 l2 l3
   (c1 : real) (c2 : real) (c3 : real).
    (f1 --> l1) net /\ (f2 --> l2) net /\ (f3 --> l3) net ==>
    ((\t. c1 * f1 t + c2 * f2 t + c3 * f3 t) -->
     (c1 * l1 + c2 * l2 + c3 * l3)) net
Proof
  rpt strip_tac >> HO_MATCH_MP_TAC LIM_ADD >> conj_tac
  >- (HO_MATCH_MP_TAC LIM_ADD >> conj_tac >> HO_MATCH_MP_TAC LIM_CMUL >>
      asm_rewrite_tac[]) >>
  HO_MATCH_MP_TAC LIM_CMUL >> asm_rewrite_tac[]
QED

(* ------------------------------------------------------------------------- *)
(* The arctangent at +-infinity                                              *)
(* ------------------------------------------------------------------------- *)

Theorem atn_mono_lt:
  !x y. x < y ==> atn x < atn y
Proof
  MATCH_MP_TAC DIFF_POS_MONO_LT_UU >> gen_tac >>
  qexists_tac `inv (1 + z pow 2)` >> rewrite_tac[DIFF_ATN] >>
  rewrite_tac[REAL_LT_INV_EQ] >>
  `0 <= z pow 2` by rewrite_tac[REAL_LE_POW2] >>
  pop_assum mp_tac >> REAL_ARITH_TAC
QED

Theorem atn_mono_le:
  !x y. x <= y ==> atn x <= atn y
Proof
  rpt strip_tac >> Cases_on `x = y` >- asm_rewrite_tac[REAL_LE_REFL] >>
  `x < y` by (ntac 2 (pop_assum mp_tac) >> REAL_ARITH_TAC) >>
  metis_tac[atn_mono_lt, REAL_LT_IMP_LE]
QED

Theorem atn_neg:
  !x. atn (-x) = -atn x
Proof
  gen_tac >> qspec_then `x` strip_assume_tac ATN_BOUNDS >>
  `-(pi / 2) < -atn x /\ -atn x < pi / 2`
    by (ntac 2 (pop_assum mp_tac) >> REAL_ARITH_TAC) >>
  `tan (-atn x) = -x` by rewrite_tac[TAN_NEG, ATN_TAN] >>
  metis_tac[TAN_ATN]
QED

Theorem atn_tends_pos:
  !e. 0 < e ==> ?B. !s. B <= s ==> abs (atn s - pi / 2) < e
Proof
  rpt strip_tac >> qabbrev_tac `e1 = min (e / 2) (pi / 4)` >>
  `0 < e1 /\ e1 < e /\ e1 < pi / 2`
    by (qunabbrev_tac `e1` >> mp_tac PI_POS >>
        qpat_x_assum `0 < e` mp_tac >> REAL_ASM_ARITH_TAC) >>
  `-(pi / 2) < pi / 2 - e1 /\ pi / 2 - e1 < pi / 2`
    by (mp_tac PI_POS >> ntac 3 (pop_assum mp_tac) >> REAL_ARITH_TAC) >>
  `atn (tan (pi / 2 - e1)) = pi / 2 - e1` by metis_tac[TAN_ATN] >>
  qexists_tac `tan (pi / 2 - e1)` >> rpt strip_tac >>
  `atn (tan (pi / 2 - e1)) <= atn s` by metis_tac[atn_mono_le] >>
  qspec_then `s` strip_assume_tac ATN_BOUNDS >>
  qpat_x_assum `atn (tan _) = _` SUBST_ALL_TAC >>
  qpat_x_assum `pi / 2 - e1 <= atn s` mp_tac >>
  qpat_x_assum `atn s < pi / 2` mp_tac >> qpat_x_assum `e1 < e` mp_tac >>
  REAL_ARITH_TAC
QED

Theorem atn_tends_neg:
  !e. 0 < e ==> ?B. !s. s <= B ==> abs (atn s + pi / 2) < e
Proof
  rpt strip_tac >> drule atn_tends_pos >>
  disch_then (qx_choose_then `B` assume_tac) >> qexists_tac `-B` >>
  rpt strip_tac >> first_x_assum (qspec_then `-s` mp_tac) >>
  rewrite_tac[atn_neg] >>
  `B <= -s` by (pop_assum mp_tac >> REAL_ARITH_TAC) >>
  asm_rewrite_tac[] >> REAL_ARITH_TAC
QED

Theorem atn_div_lim:
  !b : real. 0 < b ==>
      ((\t : real. atn (t / b)) --> (pi / 2)) at_posinfinity /\
      ((\t : real. atn (t / b)) --> (-(pi / 2))) at_neginfinity
Proof
  rpt strip_tac >>
  rewrite_tac[LIM_AT_POSINFINITY, LIM_AT_NEGINFINITY, metricTheory.dist,
              real_ge, REAL_SUB_RNEG] >> BETA_TAC >> rpt strip_tac
  >- (drule atn_tends_pos >> disch_then (qx_choose_then `B` assume_tac) >>
      qexists_tac `B * b` >> rpt strip_tac >> first_x_assum MATCH_MP_TAC >>
      metis_tac[REAL_LE_RDIV_EQ]) >>
  drule atn_tends_neg >> disch_then (qx_choose_then `B` assume_tac) >>
  qexists_tac `B * b` >> rpt strip_tac >> first_x_assum MATCH_MP_TAC >>
  metis_tac[REAL_LE_LDIV_EQ]
QED

Theorem atn_sub_div_lim:
  !x b : real. 0 < b ==>
        ((\t : real. atn ((x - t) / b)) --> (-(pi / 2))) at_posinfinity /\
        ((\t : real. atn ((x - t) / b)) --> (pi / 2)) at_neginfinity
Proof
  rpt strip_tac >>
  rewrite_tac[LIM_AT_POSINFINITY, LIM_AT_NEGINFINITY, metricTheory.dist,
              real_ge, REAL_SUB_RNEG] >> BETA_TAC >> rpt strip_tac
  >- (drule atn_tends_neg >> disch_then (qx_choose_then `B` assume_tac) >>
      qexists_tac `x - B * b` >> rpt strip_tac >> first_x_assum MATCH_MP_TAC >>
      `x - x' <= B * b` by (pop_assum mp_tac >> REAL_ARITH_TAC) >>
      metis_tac[REAL_LE_LDIV_EQ]) >>
  drule atn_tends_pos >> disch_then (qx_choose_then `B` assume_tac) >>
  qexists_tac `x - B * b` >> rpt strip_tac >> first_x_assum MATCH_MP_TAC >>
  `B * b <= x - x'` by (pop_assum mp_tac >> REAL_ARITH_TAC) >>
  metis_tac[REAL_LE_RDIV_EQ]
QED

(* ------------------------------------------------------------------------- *)
(* Measurability of the truncated Hilbert integrand                          *)
(* ------------------------------------------------------------------------- *)

Theorem contl_comp_sub[local]:
  !f x. (!y. f contl y) ==> !t. (\t. f (x - t)) contl t
Proof
  rpt strip_tac >>
  `(\t. x - t) contl t`
    by (MATCH_MP_TAC DIFF_CONT >> qexists_tac `-1` >>
        mp_tac (Q.SPEC `t` (Diff.DIFF_CONV ``\t:real. x - t``)) >>
        rewrite_tac[REAL_SUB_LZERO]) >>
  `(\t. f ((\t. x - t) t)) contl t`
    by (MATCH_MP_TAC CONT_COMPOSE >> asm_rewrite_tac[]) >>
  pop_assum mp_tac >> BETA_TAC >> rewrite_tac[]
QED

Theorem borel_abs_gt[local]:
  !e. {t | e < abs t} IN subsets borel
Proof
  gen_tac >>
  `{t | e < abs t} = {t | e < t} UNION {t | t < -e} \/
   {t | e < abs t} = UNIV`
    by (Cases_on `0 <= e`
        >- (disj1_tac >> rw[EXTENSION] >> pop_assum mp_tac >> REAL_ARITH_TAC) >>
        disj2_tac >> rw[EXTENSION] >> pop_assum mp_tac >> REAL_ARITH_TAC) >>
  pop_assum SUBST1_TAC
  >- (MATCH_MP_TAC SIGMA_ALGEBRA_UNION >>
      rewrite_tac[sigma_algebra_borel, borel_measurable_sets_gr,
                  borel_measurable_sets_less]) >>
  metis_tac[space_borel, SIGMA_ALGEBRA_SPACE, sigma_algebra_borel]
QED

Theorem pv_integrand_borel:
  !f x e. (!y. f contl y) ==>
          (\t. if e < abs t then f (x - t) / t else 0) IN
          borel_measurable borel
Proof
  rpt strip_tac >>
  `(\t. f (x - t)) IN borel_measurable borel`
    by (MATCH_MP_TAC contl_borel >> metis_tac[contl_comp_sub]) >>
  `(\t. f (x - t) / t) IN borel_measurable borel`
    by (MATCH_MP_TAC in_borel_measurable_div >>
        qexistsl_tac [`\t. f (x - t)`, `\t. t`] >>
        asm_rewrite_tac[sigma_algebra_borel, in_borel_measurable_I] >>
        BETA_TAC >> rewrite_tac[]) >>
  `(\t. (\t. f (x - t) / t) t * indicator {t | e < abs t} t) IN
   borel_measurable borel`
    by (MATCH_MP_TAC in_borel_measurable_mul_indicator >>
        asm_rewrite_tac[sigma_algebra_borel, borel_abs_gt]) >>
  `(\t. if e < abs t then f (x - t) / t else 0) =
   (\t. (\t. f (x - t) / t) t * indicator {t | e < abs t} t)`
    by (rewrite_tac[FUN_EQ_THM, real_sigmaTheory.indicator] >> BETA_TAC >>
        rw[]) >>
  pop_assum SUBST1_TAC >> asm_rewrite_tac[]
QED

val _ = export_theory ();

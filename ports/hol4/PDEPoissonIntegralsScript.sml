(* ========================================================================= *)
(* Integrals over R of exp (-a |s|) times polynomials of degree 2 times      *)
(* cos (c s) and sin (c s), from explicit antiderivatives.                  *)
(*                                                                           *)
(* For a > 0 the functions exp (-a s) ((p0 + p1 s + p2 s^2) cos (c s) +      *)
(* (q0 + q1 s + q2 s^2) sin (c s)) tend to 0 at +infinity (exp x >=          *)
(* (x / 3)^3), and their derivatives have the same form; this gives the      *)
(* improper gauge integrals over the half-lines (PDEImproperTheory).         *)
(* ========================================================================= *)

open HolKernel Parse boolLib bossLib;
open realTheory realLib transcTheory limTheory complexTheory seqTheory
     pred_setTheory extrealTheory measureTheory borelTheory real_borelTheory
     lebesgueTheory martingaleTheory lebesgue_measureTheory
     sigma_algebraTheory real_sigmaTheory real_topologyTheory
     derivativeTheory integrationTheory netsTheory combinTheory
     PDECalculusTheory PDEFourierL2Theory PDEComplexIntTheory
     PDEImproperTheory PDEFubiniTheory;

val _ = new_theory "PDEPoissonIntegrals";

(* ------------------------------------------------------------------------- *)
(* Limits at +-infinity of polynomials times exp (-a |s|)                    *)
(* ------------------------------------------------------------------------- *)
Theorem exp_ge_cube:
  !x:real. 0 <= x ==> (x / 3) pow 3 <= exp x
Proof
  rpt strip_tac >>
  `exp x = exp (x / 3) pow 3`
    by (rewrite_tac[GSYM EXP_N] >> AP_TERM_TAC >>
        ONCE_REWRITE_TAC[EQ_SYM_EQ] >> MATCH_MP_TAC REAL_DIV_LMUL >>
        REAL_ARITH_TAC) >>
  pop_assum SUBST1_TAC >> MATCH_MP_TAC POW_LE >> conj_tac
  >- (pop_assum mp_tac >> REAL_ARITH_TAC) >>
  MATCH_MP_TAC REAL_LE_TRANS >> qexists_tac `1 + x / 3` >>
  rewrite_tac[EXP_LE_X_FULL] >> REAL_ARITH_TAC
QED

Theorem poly_exp_bound:
  !(a:real) (s:real). 0 < a /\ 1 <= s ==>
        (1 + s pow 2) * exp (-(a * s)) <= 54 / (a pow 3 * s)
Proof
  rpt strip_tac >>
  `0 < s` by (pop_assum mp_tac >> REAL_ARITH_TAC) >>
  `0 < a * s` by metis_tac[REAL_LT_MUL] >>
  `0 < (a * s / 3) pow 3`
    by (MATCH_MP_TAC REAL_POW_LT >> pop_assum mp_tac >> REAL_ARITH_TAC) >>
  `(a * s / 3) pow 3 <= exp (a * s)`
    by (MATCH_MP_TAC exp_ge_cube >> qpat_x_assum `0 < a * s` mp_tac >>
        REAL_ARITH_TAC) >>
  `inv (exp (a * s)) <= inv ((a * s / 3) pow 3)`
    by (MATCH_MP_TAC REAL_LE_INV2 >> asm_rewrite_tac[]) >>
  rewrite_tac[EXP_NEG] >> MATCH_MP_TAC REAL_LE_TRANS >>
  qexists_tac `(1 + s pow 2) * inv ((a * s / 3) pow 3)` >> conj_tac
  >- (MATCH_MP_TAC REAL_LE_LMUL_IMP >> asm_rewrite_tac[] >>
      MATCH_MP_TAC REAL_LE_ADD >> rewrite_tac[REAL_POS, REAL_LE_POW2]) >>
  `a <> 0 /\ s <> 0`
    by (rpt (qpat_x_assum `0 < _` mp_tac) >> REAL_ARITH_TAC) >>
  `54 / (a pow 3 * s) - (1 + s pow 2) * inv ((a * s / 3) pow 3) =
   27 * (s pow 2 - 1) / (a pow 3 * s pow 3)`
    by (qpat_x_assum `a <> 0` mp_tac >> qpat_x_assum `s <> 0` mp_tac >>
        rpt (pop_assum kall_tac) >> RealField.REAL_FIELD_TAC) >>
  `0 <= 27 * (s pow 2 - 1) / (a pow 3 * s pow 3)`
    by (MATCH_MP_TAC REAL_LE_DIV >> conj_tac
        >- (MATCH_MP_TAC REAL_LE_MUL >> rewrite_tac[REAL_POS] >>
            `1 <= s pow 2`
              by (qspecl_then [`1`, `s`, `1`, `s`] mp_tac REAL_LE_MUL2 >>
                  asm_rewrite_tac[REAL_MUL_LID, REAL_LE_01, POW_2]) >>
            pop_assum mp_tac >> REAL_ARITH_TAC) >>
        MATCH_MP_TAC REAL_LE_MUL >> conj_tac >> MATCH_MP_TAC REAL_POW_LE >>
        rpt (qpat_x_assum `0 < _` mp_tac) >> REAL_ARITH_TAC) >>
  rpt (pop_assum mp_tac) >> REAL_ARITH_TAC
QED

Theorem lim_exp_poly_pos:
  !(G:real -> real) (a:real) (M:real).
    0 < a /\
    (!s:real. 0 <= s ==> abs (G s) <= M * ((1 + s pow 2) * exp (-(a * s)))) ==>
    (G --> 0) at_posinfinity
Proof
  rpt strip_tac >>
  rewrite_tac[LIM_AT_POSINFINITY, metricTheory.dist, real_ge,
              REAL_SUB_RZERO] >>
  rpt strip_tac >>
  qabbrev_tac `k = 54 * abs M / a pow 3` >>
  `0 < a pow 3` by (MATCH_MP_TAC REAL_POW_LT >> asm_rewrite_tac[]) >>
  `0 <= k`
    by (qunabbrev_tac `k` >> MATCH_MP_TAC REAL_LE_DIV >> conj_tac
        >- (MATCH_MP_TAC REAL_LE_MUL >> rewrite_tac[REAL_POS, ABS_POS]) >>
        MATCH_MP_TAC REAL_LT_IMP_LE >> asm_rewrite_tac[]) >>
  `0 <= k / e`
    by (MATCH_MP_TAC REAL_LE_DIV >> asm_rewrite_tac[] >>
        MATCH_MP_TAC REAL_LT_IMP_LE >> asm_rewrite_tac[]) >>
  qexists_tac `1 + k / e` >> rpt strip_tac >>
  `1 <= x /\ k / e < x` by (ntac 2 (pop_assum mp_tac) >> REAL_ARITH_TAC) >>
  `0 < x /\ 0 <= x` by (qpat_x_assum `1 <= x` mp_tac >> REAL_ARITH_TAC) >>
  `abs (G x) <= M * ((1 + x pow 2) * exp (-(a * x)))` by metis_tac[] >>
  `0 <= (1 + x pow 2) * exp (-(a * x))`
    by (MATCH_MP_TAC REAL_LE_MUL >> conj_tac
        >- (MATCH_MP_TAC REAL_LE_ADD >> rewrite_tac[REAL_POS, REAL_LE_POW2]) >>
        MATCH_MP_TAC REAL_LT_IMP_LE >> rewrite_tac[EXP_POS_LT]) >>
  `M * ((1 + x pow 2) * exp (-(a * x))) <=
   abs M * ((1 + x pow 2) * exp (-(a * x)))`
    by (MATCH_MP_TAC REAL_LE_RMUL_IMP >> asm_rewrite_tac[ABS_LE]) >>
  `(1 + x pow 2) * exp (-(a * x)) <= 54 / (a pow 3 * x)`
    by (MATCH_MP_TAC poly_exp_bound >> asm_rewrite_tac[]) >>
  `abs M * ((1 + x pow 2) * exp (-(a * x))) <= abs M * (54 / (a pow 3 * x))`
    by (MATCH_MP_TAC REAL_LE_LMUL_IMP >> asm_rewrite_tac[ABS_POS]) >>
  `a <> 0 /\ x <> 0` by (qpat_x_assum `0 < a` mp_tac >>
                         qpat_x_assum `0 < x` mp_tac >> REAL_ARITH_TAC) >>
  `abs M * (54 / (a pow 3 * x)) = k / x`
    by (qunabbrev_tac `k` >> qpat_x_assum `a <> 0` mp_tac >>
        qpat_x_assum `x <> 0` mp_tac >> rpt (pop_assum kall_tac) >>
        RealField.REAL_FIELD_TAC) >>
  `k / x < e`
    by (qpat_x_assum `0 < x`
          (fn th => rewrite_tac[MATCH_MP REAL_LT_LDIV_EQ th]) >>
        qpat_x_assum `k / e < x` mp_tac >>
        qpat_x_assum `0 < e`
          (fn th => rewrite_tac[MATCH_MP REAL_LT_LDIV_EQ th]) >>
        strip_tac >> ONCE_REWRITE_TAC[REAL_MUL_COMM] >> asm_rewrite_tac[]) >>
  qpat_x_assum `abs M * (54 / _) = _` SUBST_ALL_TAC >>
  qpat_x_assum `abs (G x) <= _` mp_tac >>
  qpat_x_assum `M * _ <= _` mp_tac >>
  qpat_x_assum `abs M * ((1 + _) * _) <= _` mp_tac >>
  qpat_x_assum `k / x < e` mp_tac >>
  rpt (pop_assum kall_tac) >> REAL_ARITH_TAC
QED

Theorem lim_exp_poly_neg:
  !(G:real -> real) (a:real) (M:real).
    0 < a /\
    (!s:real. s <= 0 ==> abs (G s) <= M * ((1 + s pow 2) * exp (a * s))) ==>
    (G --> 0) at_neginfinity
Proof
  rpt strip_tac >>
  `((\s. G (-s)) --> 0) at_posinfinity`
    by (MATCH_MP_TAC lim_exp_poly_pos >> qexistsl_tac [`a`, `M`] >>
        asm_rewrite_tac[] >> rpt strip_tac >> BETA_TAC >>
        `-s <= 0` by (pop_assum mp_tac >> REAL_ARITH_TAC) >>
        first_x_assum drule >>
        rewrite_tac[POW_2, REAL_MUL_RNEG, REAL_NEG_MUL2]) >>
  pop_assum mp_tac >>
  rewrite_tac[LIM_AT_POSINFINITY, LIM_AT_NEGINFINITY, real_ge] >>
  BETA_TAC >> rpt strip_tac >>
  first_x_assum (qspec_then `e` mp_tac) >> asm_rewrite_tac[] >>
  disch_then (qx_choose_then `B` assume_tac) >>
  qexists_tac `-B` >> rpt strip_tac >>
  first_x_assum (qspec_then `-x` mp_tac) >> rewrite_tac[REAL_NEG_NEG] >>
  disch_then MATCH_MP_TAC >> pop_assum mp_tac >> REAL_ARITH_TAC
QED

(* ------------------------------------------------------------------------- *)
(* Derivatives through Diff.DIFF_CONV (as in PDEStretchingScript.sml)       *)
(* ------------------------------------------------------------------------- *)

Theorem diffl_value_imp[local]:
  !P f l m x. (P ==> (f diffl l) x) ==> P /\ l = m ==> (f diffl m) x
Proof
  rw[] >> metis_tac[]
QED

Theorem diffl_value[local]:
  !f l m x. (f diffl l) x ==> l = m ==> (f diffl m) x
Proof
  rpt strip_tac >> metis_tac[]
QED

fun diffl_conv_tac (asl, w) =
  let
    val (dfm, x) = dest_comb w
    val (df, m) = dest_comb dfm
    val th = SPEC x (Diff.DIFF_CONV (rand df))
  in
    if is_imp_only (concl th) then
      MATCH_MP_TAC (MATCH_MP diffl_value_imp th) (asl, w)
    else MATCH_MP_TAC (MATCH_MP diffl_value th) (asl, w)
  end;

(* The derivative of exp (-a s) times polynomials of degree 2 in s times    *)
(* cos (c s) and sin (c s).                                                  *)
Theorem diffl_exp_poly_trig:
  !(a:real) (c:real) (p0:real) (p1:real) (p2:real) (q0:real) (q1:real)
   (q2:real) (x:real).
    ((\s. exp (-(a * s)) *
          ((p0 + p1 * s + p2 * s pow 2) * cos (c * s) +
           (q0 + q1 * s + q2 * s pow 2) * sin (c * s))) diffl
     (exp (-(a * x)) *
      (((p1 - a * p0 + c * q0) + (2 * p2 - a * p1 + c * q1) * x +
        (c * q2 - a * p2) * x pow 2) * cos (c * x) +
       ((q1 - a * q0 - c * p0) + (2 * q2 - a * q1 - c * p1) * x +
        (-(a * q2) - c * p2) * x pow 2) * sin (c * x)))) x
Proof
  rpt gen_tac >> diffl_conv_tac >> CONV_TAC reduceLib.REDUCE_CONV >>
  RealField.REAL_FIELD_TAC
QED

(* ------------------------------------------------------------------------- *)
(* Bounds and the half-line integrals                                        *)
(* ------------------------------------------------------------------------- *)

Theorem abs_le_one_add_sq[local]:
  !s:real. abs s <= 1 + s pow 2
Proof
  gen_tac >> `0 <= (abs s - 1) pow 2` by rewrite_tac[REAL_LE_POW2] >>
  `s pow 2 = abs s pow 2` by rewrite_tac[REAL_POW2_ABS] >>
  pop_assum SUBST1_TAC >> `0 <= abs s` by rewrite_tac[ABS_POS] >>
  qabbrev_tac `t = abs s` >>
  `(t - 1) pow 2 = t pow 2 - 2 * t + 1` by RealField.REAL_FIELD_TAC >>
  `0 <= s pow 2` by rewrite_tac[REAL_LE_POW2] >>
  rpt (pop_assum mp_tac) >> REAL_ARITH_TAC
QED

Theorem abs_poly2_le[local]:
  !(p0:real) (p1:real) (p2:real) (s:real).
    abs (p0 + p1 * s + p2 * s pow 2) <=
    (abs p0 + abs p1 + abs p2) * (1 + s pow 2)
Proof
  rpt gen_tac >>
  `abs (p0 + p1 * s + p2 * s pow 2) <=
   abs p0 + abs p1 * abs s + abs p2 * s pow 2`
    by (`abs (s pow 2) = s pow 2` by rewrite_tac[ABS_REFL, REAL_LE_POW2] >>
        `abs (p0 + p1 * s + p2 * s pow 2) <=
         abs (p0 + p1 * s) + abs (p2 * s pow 2)`
          by rewrite_tac[ABS_TRIANGLE] >>
        `abs (p0 + p1 * s) <= abs p0 + abs (p1 * s)`
          by rewrite_tac[ABS_TRIANGLE] >>
        rpt (pop_assum mp_tac) >> rewrite_tac[ABS_MUL] >> REAL_ARITH_TAC) >>
  `abs p1 * abs s <= abs p1 * (1 + s pow 2)`
    by (MATCH_MP_TAC REAL_LE_LMUL_IMP >>
        rewrite_tac[ABS_POS, abs_le_one_add_sq]) >>
  `abs p2 * s pow 2 <= abs p2 * (1 + s pow 2)`
    by (MATCH_MP_TAC REAL_LE_LMUL_IMP >> rewrite_tac[ABS_POS] >>
        REAL_ARITH_TAC) >>
  `abs p0 * 1 <= abs p0 * (1 + s pow 2)`
    by (MATCH_MP_TAC REAL_LE_LMUL_IMP >> rewrite_tac[ABS_POS] >>
        `0 <= s pow 2` by rewrite_tac[REAL_LE_POW2] >>
        pop_assum mp_tac >> REAL_ARITH_TAC) >>
  rpt (pop_assum mp_tac) >>
  rewrite_tac[REAL_ADD_RDISTRIB, REAL_MUL_RID] >> REAL_ARITH_TAC
QED

Theorem abs_exp_poly_trig_le:
  !(u:real) (c:real) (p0:real) (p1:real) (p2:real) (q0:real) (q1:real)
   (q2:real) (s:real).
    abs (exp u *
         ((p0 + p1 * s + p2 * s pow 2) * cos (c * s) +
          (q0 + q1 * s + q2 * s pow 2) * sin (c * s))) <=
    (abs p0 + abs p1 + abs p2 + abs q0 + abs q1 + abs q2) *
    ((1 + s pow 2) * exp u)
Proof
  rpt gen_tac >>
  qabbrev_tac `X = p0 + p1 * s + p2 * s pow 2` >>
  qabbrev_tac `Y = q0 + q1 * s + q2 * s pow 2` >>
  `abs X <= (abs p0 + abs p1 + abs p2) * (1 + s pow 2)`
    by (qunabbrev_tac `X` >> rewrite_tac[abs_poly2_le]) >>
  `abs Y <= (abs q0 + abs q1 + abs q2) * (1 + s pow 2)`
    by (qunabbrev_tac `Y` >> rewrite_tac[abs_poly2_le]) >>
  `abs (X * cos (c * s)) <= abs X`
    by (rewrite_tac[ABS_MUL] >>
        qspecl_then [`abs X`, `abs (cos (c * s))`, `1`] mp_tac
          REAL_LE_LMUL_IMP >>
        rewrite_tac[ABS_POS, COS_BOUND, REAL_MUL_RID]) >>
  `abs (Y * sin (c * s)) <= abs Y`
    by (rewrite_tac[ABS_MUL] >>
        qspecl_then [`abs Y`, `abs (sin (c * s))`, `1`] mp_tac
          REAL_LE_LMUL_IMP >>
        rewrite_tac[ABS_POS, SIN_BOUND, REAL_MUL_RID]) >>
  `abs (X * cos (c * s) + Y * sin (c * s)) <=
   (abs p0 + abs p1 + abs p2 + abs q0 + abs q1 + abs q2) * (1 + s pow 2)`
    by (`abs (X * cos (c * s) + Y * sin (c * s)) <=
         abs (X * cos (c * s)) + abs (Y * sin (c * s))`
          by rewrite_tac[ABS_TRIANGLE] >>
        rpt (pop_assum mp_tac) >> rewrite_tac[REAL_ADD_RDISTRIB] >>
        REAL_ARITH_TAC) >>
  rewrite_tac[ABS_MUL] >>
  `abs (exp u) = exp u` by rewrite_tac[ABS_REFL, EXP_POS_LE] >>
  pop_assum SUBST1_TAC >>
  `(abs p0 + abs p1 + abs p2 + abs q0 + abs q1 + abs q2) *
   ((1 + s pow 2) * exp u) =
   exp u * ((abs p0 + abs p1 + abs p2 + abs q0 + abs q1 + abs q2) *
            (1 + s pow 2))` by RealField.REAL_FIELD_TAC >>
  pop_assum SUBST1_TAC >> MATCH_MP_TAC REAL_LE_LMUL_IMP >>
  asm_rewrite_tac[EXP_POS_LE]
QED

Theorem diffl_exp_poly_trig_left:
  !(a:real) (c:real) (r0:real) (r1:real) (r2:real) (t0:real) (t1:real)
   (t2:real) (x:real).
    ((\s. exp (a * s) *
          ((r0 + r1 * s + r2 * s pow 2) * cos (c * s) +
           (t0 + t1 * s + t2 * s pow 2) * sin (c * s))) diffl
     (exp (a * x) *
      (((r1 + a * r0 + c * t0) + (2 * r2 + a * r1 + c * t1) * x +
        (c * t2 + a * r2) * x pow 2) * cos (c * x) +
       ((t1 + a * t0 - c * r0) + (2 * t2 + a * t1 - c * r1) * x +
        (a * t2 - c * r2) * x pow 2) * sin (c * x)))) x
Proof
  rpt gen_tac >> diffl_conv_tac >> CONV_TAC reduceLib.REDUCE_CONV >>
  RealField.REAL_FIELD_TAC
QED

Theorem has_integral_right_half_eq[local]:
  !g G c Lp v. (!x. c <= x ==> (G diffl g x) x) /\ (G --> Lp) at_posinfinity /\
               Lp - G c = v ==>
               ((\x. if c < x then g x else 0) has_integral v) UNIV
Proof
  rpt strip_tac >> pop_assum (SUBST1_TAC o SYM) >>
  MATCH_MP_TAC has_integral_right_half >> asm_rewrite_tac[]
QED

Theorem has_integral_left_half_eq[local]:
  !g G c Lm v. (!x. x <= c ==> (G diffl g x) x) /\ (G --> Lm) at_neginfinity /\
               G c - Lm = v ==>
               ((\x. if x < c then g x else 0) has_integral v) UNIV
Proof
  rpt strip_tac >> pop_assum (SUBST1_TAC o SYM) >>
  MATCH_MP_TAC has_integral_left_half >> asm_rewrite_tac[]
QED

Theorem has_integral_exp_poly_trig_right:
  !(a:real) (c:real) (p0:real) (p1:real) (p2:real) (q0:real) (q1:real)
   (q2:real).
    0 < a ==>
    ((\x. if 0 < x then
            exp (-(a * x)) *
            (((p1 - a * p0 + c * q0) + (2 * p2 - a * p1 + c * q1) * x +
              (c * q2 - a * p2) * x pow 2) * cos (c * x) +
             ((q1 - a * q0 - c * p0) + (2 * q2 - a * q1 - c * p1) * x +
              (-(a * q2) - c * p2) * x pow 2) * sin (c * x))
          else 0) has_integral (-p0)) UNIV
Proof
  rpt strip_tac >> HO_MATCH_MP_TAC has_integral_right_half_eq >>
  qexistsl_tac [`\s. exp (-(a * s)) *
                     ((p0 + p1 * s + p2 * s pow 2) * cos (c * s) +
                      (q0 + q1 * s + q2 * s pow 2) * sin (c * s))`, `0`] >>
  rpt conj_tac
  >- (rpt strip_tac >> BETA_TAC >> MATCH_ACCEPT_TAC diffl_exp_poly_trig)
  >- (MATCH_MP_TAC lim_exp_poly_pos >>
      qexistsl_tac [`a`,
                    `abs p0 + abs p1 + abs p2 + abs q0 + abs q1 + abs q2`] >>
      asm_rewrite_tac[] >> rpt strip_tac >> BETA_TAC >>
      MATCH_ACCEPT_TAC abs_exp_poly_trig_le) >>
  BETA_TAC >>
  rewrite_tac[REAL_MUL_RZERO, REAL_NEG_0, EXP_0, COS_0, SIN_0,
              POW_2, REAL_ADD_RID, REAL_MUL_LID, REAL_MUL_RID] >>
  REAL_ARITH_TAC
QED

Theorem has_integral_exp_poly_trig_left:
  !(a:real) (c:real) (r0:real) (r1:real) (r2:real) (t0:real) (t1:real)
   (t2:real).
    0 < a ==>
    ((\x. if x < 0 then
            exp (a * x) *
            (((r1 + a * r0 + c * t0) + (2 * r2 + a * r1 + c * t1) * x +
              (c * t2 + a * r2) * x pow 2) * cos (c * x) +
             ((t1 + a * t0 - c * r0) + (2 * t2 + a * t1 - c * r1) * x +
              (a * t2 - c * r2) * x pow 2) * sin (c * x))
          else 0) has_integral r0) UNIV
Proof
  rpt strip_tac >> HO_MATCH_MP_TAC has_integral_left_half_eq >>
  qexistsl_tac [`\s. exp (a * s) *
                     ((r0 + r1 * s + r2 * s pow 2) * cos (c * s) +
                      (t0 + t1 * s + t2 * s pow 2) * sin (c * s))`, `0`] >>
  rpt conj_tac
  >- (rpt strip_tac >> BETA_TAC >> MATCH_ACCEPT_TAC diffl_exp_poly_trig_left)
  >- (MATCH_MP_TAC lim_exp_poly_neg >>
      qexistsl_tac [`a`,
                    `abs r0 + abs r1 + abs r2 + abs t0 + abs t1 + abs t2`] >>
      asm_rewrite_tac[] >> rpt strip_tac >> BETA_TAC >>
      MATCH_ACCEPT_TAC abs_exp_poly_trig_le) >>
  BETA_TAC >>
  rewrite_tac[REAL_MUL_RZERO, REAL_NEG_0, EXP_0, COS_0, SIN_0,
              POW_2, REAL_ADD_RID, REAL_MUL_LID, REAL_MUL_RID] >>
  REAL_ARITH_TAC
QED

(* The whole line: the two half-line antiderivatives glued at 0. *)

Theorem has_integral_glue_zero[local]:
  !(f:real -> real) (g:real -> real) (h:real -> real) (k:real) (l:real).
    ((\x. if 0 < x then g x else 0) has_integral k) UNIV /\
    ((\x. if x < 0 then h x else 0) has_integral l) UNIV /\
    (!x:real. 0 < x ==> f x = g x) /\ (!x:real. x < 0 ==> f x = h x) ==>
    (f has_integral (k + l)) UNIV
Proof
  rpt strip_tac >> MATCH_MP_TAC HAS_INTEGRAL_SPIKE >>
  qexistsl_tac [`\x. (\x. if 0 < x then g x else 0) x +
                     (\x. if x < 0 then h x else 0) x`, `{0}`] >>
  rewrite_tac[NEGLIGIBLE_SING] >> conj_tac
  >- (simp_tac bool_ss [IN_DIFF, IN_UNIV, IN_SING] >> rpt strip_tac >>
      Cases_on `0 < x`
      >- (`~(x < 0)` by (pop_assum mp_tac >> REAL_ARITH_TAC) >>
          asm_simp_tac bool_ss [REAL_ADD_RID])
      >- (`x < 0` by (qpat_x_assum `~(x = 0)` mp_tac >>
                      qpat_x_assum `~(0 < x)` mp_tac >> REAL_ARITH_TAC) >>
          asm_simp_tac bool_ss [REAL_ADD_LID])) >>
  MATCH_MP_TAC HAS_INTEGRAL_ADD >> asm_rewrite_tac[]
QED

Theorem has_integral_exp_poly_trig:
  !(f:real -> real) (a:real) (c:real) (p0:real) (p1:real) (p2:real)
   (q0:real) (q1:real) (q2:real) (r0:real) (r1:real) (r2:real) (t0:real)
   (t1:real) (t2:real).
    0 < a /\
    (!x:real. 0 < x ==>
       f x = exp (-(a * x)) *
             (((p1 - a * p0 + c * q0) + (2 * p2 - a * p1 + c * q1) * x +
               (c * q2 - a * p2) * x pow 2) * cos (c * x) +
              ((q1 - a * q0 - c * p0) + (2 * q2 - a * q1 - c * p1) * x +
               (-(a * q2) - c * p2) * x pow 2) * sin (c * x))) /\
    (!x:real. x < 0 ==>
       f x = exp (a * x) *
             (((r1 + a * r0 + c * t0) + (2 * r2 + a * r1 + c * t1) * x +
               (c * t2 + a * r2) * x pow 2) * cos (c * x) +
              ((t1 + a * t0 - c * r0) + (2 * t2 + a * t1 - c * r1) * x +
               (a * t2 - c * r2) * x pow 2) * sin (c * x))) ==>
    (f has_integral (r0 - p0)) UNIV
Proof
  rpt strip_tac >>
  `r0 - p0 = -p0 + r0` by REAL_ARITH_TAC >> pop_assum SUBST1_TAC >>
  MATCH_MP_TAC has_integral_glue_zero >>
  qexistsl_tac
    [`\x:real. exp (-(a * x)) *
             (((p1 - a * p0 + c * q0) + (2 * p2 - a * p1 + c * q1) * x +
               (c * q2 - a * p2) * x pow 2) * cos (c * x) +
              ((q1 - a * q0 - c * p0) + (2 * q2 - a * q1 - c * p1) * x +
               (-(a * q2) - c * p2) * x pow 2) * sin (c * x))`,
     `\x:real. exp (a * x) *
             (((r1 + a * r0 + c * t0) + (2 * r2 + a * r1 + c * t1) * x +
               (c * t2 + a * r2) * x pow 2) * cos (c * x) +
              ((t1 + a * t0 - c * r0) + (2 * t2 + a * t1 - c * r1) * x +
               (a * t2 - c * r2) * x pow 2) * sin (c * x))`] >>
  BETA_TAC >>
  asm_simp_tac bool_ss [has_integral_exp_poly_trig_right,
                        has_integral_exp_poly_trig_left]
QED

(* ------------------------------------------------------------------------- *)
(* The Lebesgue integral: (1 + s^2) exp (-a |s|) dominates every function   *)
(* of the form above, so rint_has_integral_bound turns the gauge integral   *)
(* into rintegrable f /\ rint f = r0 - p0 (f 0 is unconstrained).           *)
(* ------------------------------------------------------------------------- *)

Theorem has_integral_poly_exp_abs:
  !(a:real). 0 < a ==>
    ((\x:real. (1 + x pow 2) * exp (-(a * abs x))) has_integral
     (2 / a + 4 / a pow 3)) UNIV
Proof
  rpt strip_tac >> `a <> 0` by (pop_assum mp_tac >> REAL_ARITH_TAC) >>
  `2 / a + 4 / a pow 3 = (1 / a + 2 / a pow 3) - (-(1 / a) - 2 / a pow 3)`
    by (pop_assum mp_tac >> rpt (pop_assum kall_tac) >>
        RealField.REAL_FIELD_TAC) >>
  pop_assum SUBST1_TAC >> MATCH_MP_TAC has_integral_exp_poly_trig >>
  qexistsl_tac [`a`, `0`, `-(2 / a pow 2)`, `-(1 / a)`, `0`, `0`, `0`,
                `-(2 / a pow 2)`, `1 / a`, `0`, `0`, `0`] >>
  asm_rewrite_tac[] >>
  rewrite_tac[REAL_MUL_LZERO, COS_0, SIN_0, REAL_MUL_RZERO, REAL_ADD_RID,
              REAL_SUB_RZERO, REAL_MUL_RID] >>
  conj_tac >> rpt strip_tac >> BETA_TAC
  >- (`abs x = x` by (pop_assum mp_tac >> REAL_ARITH_TAC) >>
      pop_assum SUBST1_TAC >> qpat_x_assum `a <> 0` mp_tac >>
      rpt (pop_assum kall_tac) >> RealField.REAL_FIELD_TAC)
  >- (`abs x = -x` by (pop_assum mp_tac >> REAL_ARITH_TAC) >>
      pop_assum SUBST1_TAC >>
      rewrite_tac[REAL_MUL_RNEG, REAL_NEG_NEG] >>
      qpat_x_assum `a <> 0` mp_tac >>
      rpt (pop_assum kall_tac) >> RealField.REAL_FIELD_TAC)
QED

Theorem abs_exp_poly_trig_halves:
  !(f:real -> real) (a:real) (c:real) (P0:real) (P1:real) (P2:real)
   (Q0:real) (Q1:real) (Q2:real) (R0:real) (R1:real) (R2:real) (T0:real)
   (T1:real) (T2:real).
    (!x:real. 0 < x ==>
       f x = exp (-(a * x)) *
             ((P0 + P1 * x + P2 * x pow 2) * cos (c * x) +
              (Q0 + Q1 * x + Q2 * x pow 2) * sin (c * x))) /\
    (!x:real. x < 0 ==>
       f x = exp (a * x) *
             ((R0 + R1 * x + R2 * x pow 2) * cos (c * x) +
              (T0 + T1 * x + T2 * x pow 2) * sin (c * x))) ==>
    !x:real.
      abs (f x) <=
      ((abs P0 + abs P1 + abs P2 + abs Q0 + abs Q1 + abs Q2) +
       (abs R0 + abs R1 + abs R2 + abs T0 + abs T1 + abs T2) + abs (f 0)) *
      ((1 + x pow 2) * exp (-(a * abs x)))
Proof
  rpt strip_tac >>
  qabbrev_tac `MP = abs P0 + abs P1 + abs P2 + abs Q0 + abs Q1 + abs Q2` >>
  qabbrev_tac `MR = abs R0 + abs R1 + abs R2 + abs T0 + abs T1 + abs T2` >>
  `0 <= MP /\ 0 <= MR`
    by (UNABBREV_ALL_TAC >> rpt (pop_assum kall_tac) >>
        `!y:real. 0 <= abs y` by rewrite_tac[ABS_POS] >>
        conj_tac >> REPEAT (MATCH_MP_TAC REAL_LE_ADD >> conj_tac) >>
        ASM_REWRITE_TAC[]) >>
  `0 <= abs (f 0)` by rewrite_tac[ABS_POS] >>
  `0 <= (1 + x pow 2) * exp (-(a * abs x))`
    by (MATCH_MP_TAC REAL_LE_MUL >> rewrite_tac[EXP_POS_LE] >>
        qspec_then `x` mp_tac REAL_LE_POW2 >> REAL_ARITH_TAC) >>
  `x < 0 \/ x = 0 \/ 0 < x` by REAL_ARITH_TAC >| [
    `abs (f x) <= MR * ((1 + x pow 2) * exp (-(a * abs x)))`
      by (`exp (-(a * abs x)) = exp (a * x)`
            by (AP_TERM_TAC >>
                `abs x = -x`
                   by (qpat_x_assum `x < 0` mp_tac >> REAL_ARITH_TAC) >>
                pop_assum SUBST1_TAC >> REAL_ARITH_TAC) >>
          pop_assum SUBST1_TAC >> res_tac >> pop_assum SUBST1_TAC >>
          qunabbrev_tac `MR` >> MATCH_ACCEPT_TAC abs_exp_poly_trig_le) >>
      MATCH_MP_TAC REAL_LE_TRANS >>
      qexists_tac `MR * ((1 + x pow 2) * exp (-(a * abs x)))` >>
      ASM_REWRITE_TAC[] >> MATCH_MP_TAC REAL_LE_RMUL_IMP >>
      ASM_REWRITE_TAC[] >> rpt (qpat_x_assum `_ <= _` mp_tac) >>
      REAL_ARITH_TAC,
    pop_assum SUBST_ALL_TAC >>
    `(0:real) pow 2 = 0` by rewrite_tac[POW_2, REAL_MUL_LZERO] >>
    pop_assum SUBST1_TAC >>
    rewrite_tac[ABS_0, REAL_MUL_RZERO, REAL_NEG_0, EXP_0, REAL_ADD_RID,
                REAL_MUL_RID] >>
    rpt (qpat_x_assum `0 <= MP` mp_tac >> qpat_x_assum `0 <= MR` mp_tac) >>
    REAL_ARITH_TAC,
    `abs (f x) <= MP * ((1 + x pow 2) * exp (-(a * abs x)))`
      by (`abs x = x` by (qpat_x_assum `0 < x` mp_tac >> REAL_ARITH_TAC) >>
          pop_assum SUBST1_TAC >> res_tac >> pop_assum SUBST1_TAC >>
          qunabbrev_tac `MP` >> MATCH_ACCEPT_TAC abs_exp_poly_trig_le) >>
      MATCH_MP_TAC REAL_LE_TRANS >>
      qexists_tac `MP * ((1 + x pow 2) * exp (-(a * abs x)))` >>
      ASM_REWRITE_TAC[] >> MATCH_MP_TAC REAL_LE_RMUL_IMP >>
      ASM_REWRITE_TAC[] >> rpt (qpat_x_assum `_ <= _` mp_tac) >>
      REAL_ARITH_TAC]
QED

Theorem rint_exp_poly_trig:
  !(f:real -> real) (a:real) (c:real) (p0:real) (p1:real) (p2:real)
   (q0:real) (q1:real) (q2:real) (r0:real) (r1:real) (r2:real) (t0:real)
   (t1:real) (t2:real).
    0 < a /\ f IN borel_measurable borel /\
    (!x:real. 0 < x ==>
       f x = exp (-(a * x)) *
             (((p1 - a * p0 + c * q0) + (2 * p2 - a * p1 + c * q1) * x +
               (c * q2 - a * p2) * x pow 2) * cos (c * x) +
              ((q1 - a * q0 - c * p0) + (2 * q2 - a * q1 - c * p1) * x +
               (-(a * q2) - c * p2) * x pow 2) * sin (c * x))) /\
    (!x:real. x < 0 ==>
       f x = exp (a * x) *
             (((r1 + a * r0 + c * t0) + (2 * r2 + a * r1 + c * t1) * x +
               (c * t2 + a * r2) * x pow 2) * cos (c * x) +
              ((t1 + a * t0 - c * r0) + (2 * t2 + a * t1 - c * r1) * x +
               (a * t2 - c * r2) * x pow 2) * sin (c * x))) ==>
    rintegrable f /\ rint f = r0 - p0
Proof
  rpt gen_tac >> strip_tac >>
  MATCH_MP_TAC rint_has_integral_bound >>
  qmatch_assum_abbrev_tac `!x:real. 0 < x ==> f x = exp (-(a * x)) *
     ((P0 + P1 * x + P2 * x pow 2) * cos (c * x) +
      (Q0 + Q1 * x + Q2 * x pow 2) * sin (c * x))` >>
  qmatch_assum_abbrev_tac `!x:real. x < 0 ==> f x = exp (a * x) *
     ((R0 + R1 * x + R2 * x pow 2) * cos (c * x) +
      (T0 + T1 * x + T2 * x pow 2) * sin (c * x))` >>
  qabbrev_tac `C = (abs P0 + abs P1 + abs P2 + abs Q0 + abs Q1 + abs Q2) +
     (abs R0 + abs R1 + abs R2 + abs T0 + abs T1 + abs T2) + abs (f 0)` >>
  qexistsl_tac [`\x. C * ((1 + x pow 2) * exp (-(a * abs x)))`,
                `C * (2 / a + 4 / a pow 3)`] >>
  ASM_REWRITE_TAC[] >> rpt conj_tac >| [
    BETA_TAC >> qunabbrev_tac `C` >>
    MATCH_MP_TAC abs_exp_poly_trig_halves >> qexists_tac `c` >>
    ASM_REWRITE_TAC[],
    MATCH_MP_TAC (BETA_RULE (Q.ISPEC
      `\x:real. (1 + x pow 2) * exp (-((a:real) * abs x))`
      HAS_INTEGRAL_CMUL)) >>
    MATCH_MP_TAC has_integral_poly_exp_abs >> ASM_REWRITE_TAC[],
    MATCH_MP_TAC has_integral_exp_poly_trig >>
    qexistsl_tac [`a`, `c`, `p1`, `p2`, `q0`, `q1`, `q2`, `r1`, `r2`, `t0`,
                  `t1`, `t2`] >>
    UNABBREV_ALL_TAC >> ASM_REWRITE_TAC[]]
QED

(* ------------------------------------------------------------------------- *)
(* Borel measurability of real functions built from constants, the identity, *)
(* + - * neg exp cos sin abs pow; bm_tac applies the rules structurally.     *)
(* ------------------------------------------------------------------------- *)

Theorem bm_const:
  !(k:real). (\x:real. k) IN borel_measurable borel
Proof
  gen_tac >> MATCH_MP_TAC in_borel_measurable_const >>
  qexists_tac `k` >> rw[sigma_algebra_borel]
QED

Theorem bm_id:
  (\x:real. x) IN borel_measurable borel
Proof
  rewrite_tac[in_borel_measurable_I]
QED

Theorem bm_add:
  !(p:real -> real) (q:real -> real).
    p IN borel_measurable borel /\ q IN borel_measurable borel ==>
    (\x. p x + q x) IN borel_measurable borel
Proof
  rpt strip_tac >> HO_MATCH_MP_TAC in_borel_measurable_add2 >>
  ASM_REWRITE_TAC[sigma_algebra_borel]
QED

Theorem bm_sub:
  !(p:real -> real) (q:real -> real).
    p IN borel_measurable borel /\ q IN borel_measurable borel ==>
    (\x. p x - q x) IN borel_measurable borel
Proof
  rpt strip_tac >> HO_MATCH_MP_TAC in_borel_measurable_sub2 >>
  ASM_REWRITE_TAC[sigma_algebra_borel]
QED

Theorem bm_mul:
  !(p:real -> real) (q:real -> real).
    p IN borel_measurable borel /\ q IN borel_measurable borel ==>
    (\x. p x * q x) IN borel_measurable borel
Proof
  rpt strip_tac >> HO_MATCH_MP_TAC in_borel_measurable_mul2 >>
  ASM_REWRITE_TAC[sigma_algebra_borel]
QED

Theorem bm_neg:
  !(p:real -> real). p IN borel_measurable borel ==>
    (\x. -p x) IN borel_measurable borel
Proof
  rpt strip_tac >> HO_MATCH_MP_TAC in_borel_measurable_ainv >>
  ASM_REWRITE_TAC[sigma_algebra_borel]
QED

Theorem bm_comp[local]:
  !(g:real -> real) (p:real -> real).
    g IN borel_measurable borel /\ p IN borel_measurable borel ==>
    (\x. g (p x)) IN borel_measurable borel
Proof
  rpt strip_tac >> MATCH_MP_TAC in_measurable_borel_comp_borel >>
  qexistsl_tac [`g`, `p`] >> ASM_REWRITE_TAC[] >> rw[]
QED

Theorem bm_exp:
  !(p:real -> real). p IN borel_measurable borel ==>
    (\x. exp (p x)) IN borel_measurable borel
Proof
  rpt strip_tac >> HO_MATCH_MP_TAC bm_comp >>
  ASM_REWRITE_TAC[in_measurable_borel_borel_exp]
QED

Theorem bm_cos:
  !(p:real -> real). p IN borel_measurable borel ==>
    (\x. cos (p x)) IN borel_measurable borel
Proof
  rpt strip_tac >> HO_MATCH_MP_TAC bm_comp >> ASM_REWRITE_TAC[cos_borel]
QED

Theorem bm_sin:
  !(p:real -> real). p IN borel_measurable borel ==>
    (\x. sin (p x)) IN borel_measurable borel
Proof
  rpt strip_tac >> HO_MATCH_MP_TAC bm_comp >> ASM_REWRITE_TAC[sin_borel]
QED

Theorem bm_abs:
  !(p:real -> real). p IN borel_measurable borel ==>
    (\x. abs (p x)) IN borel_measurable borel
Proof
  rpt strip_tac >> HO_MATCH_MP_TAC bm_comp >>
  ASM_REWRITE_TAC[in_measurable_borel_borel_abs]
QED

Theorem bm_pow:
  !(p:real -> real) (n:num). p IN borel_measurable borel ==>
    (\x. p x pow n) IN borel_measurable borel
Proof
  rpt strip_tac >> MATCH_MP_TAC in_borel_measurable_pow >>
  qexistsl_tac [`n`, `p`] >> ASM_REWRITE_TAC[sigma_algebra_borel] >> rw[]
QED

val bm_tac =
  rpt (FIRST [MATCH_ACCEPT_TAC bm_const, MATCH_ACCEPT_TAC bm_id, CONJ_TAC,
              MATCH_ACCEPT_TAC in_measurable_borel_borel_exp,
              MATCH_ACCEPT_TAC in_measurable_borel_borel_abs,
              MATCH_ACCEPT_TAC cos_borel, MATCH_ACCEPT_TAC sin_borel,
              HO_MATCH_MP_TAC bm_add, HO_MATCH_MP_TAC bm_sub,
              HO_MATCH_MP_TAC bm_mul, HO_MATCH_MP_TAC bm_neg,
              HO_MATCH_MP_TAC bm_exp, HO_MATCH_MP_TAC bm_cos,
              HO_MATCH_MP_TAC bm_sin, HO_MATCH_MP_TAC bm_abs,
              HO_MATCH_MP_TAC bm_pow]);

(* ------------------------------------------------------------------------- *)
(* Whole-line integrals of exp (-a |s|) times degree-1 polynomials times     *)
(* cos (c s) and sin (c s), given by the two half-line formulas.             *)
(* ------------------------------------------------------------------------- *)

Theorem rint_exp_lin_trig:
  !(f:real -> real) (a:real) (c:real) (P0:real) (P1:real) (Q0:real) (Q1:real)
   (R0:real) (R1:real) (T0:real) (T1:real).
    0 < a /\ f IN borel_measurable borel /\
    (!x:real. 0 < x ==>
       f x = exp (-(a * x)) *
             ((P0 + P1 * x) * cos (c * x) + (Q0 + Q1 * x) * sin (c * x))) /\
    (!x:real. x < 0 ==>
       f x = exp (a * x) *
             ((R0 + R1 * x) * cos (c * x) + (T0 + T1 * x) * sin (c * x))) ==>
    rintegrable f /\
    rint f = (a * (P0 + R0) + c * (Q0 - T0)) / (a pow 2 + c pow 2) +
             ((a pow 2 - c pow 2) * (P1 - R1) + 2 * a * c * (Q1 + T1)) /
             (a pow 2 + c pow 2) pow 2
Proof
  rpt gen_tac >> strip_tac >>
  `a pow 2 + c pow 2 <> 0`
    by (`0 < a pow 2` by (MATCH_MP_TAC REAL_POW_LT >> ASM_REWRITE_TAC[]) >>
        `0 <= c pow 2` by rewrite_tac[REAL_LE_POW2] >>
        rpt (qpat_x_assum `0 < a pow 2` mp_tac) >>
        rpt (qpat_x_assum `0 <= c pow 2` mp_tac) >>
        rpt (pop_assum kall_tac) >> REAL_ARITH_TAC) >>
  `(a pow 2 + c pow 2) pow 2 <> 0`
    by (MATCH_MP_TAC POW_NZ >> ASM_REWRITE_TAC[]) >>
  `(a * (P0 + R0) + c * (Q0 - T0)) / (a pow 2 + c pow 2) +
   ((a pow 2 - c pow 2) * (P1 - R1) + 2 * a * c * (Q1 + T1)) /
   (a pow 2 + c pow 2) pow 2 =
   (R0 * a pow 3 + R0 * a * c pow 2 - R1 * a pow 2 + R1 * c pow 2 -
    T0 * a pow 2 * c - T0 * c pow 3 + 2 * T1 * a * c) /
   (a pow 2 + c pow 2) pow 2 -
   -(P0 * a pow 3 + P0 * a * c pow 2 + P1 * a pow 2 - P1 * c pow 2 +
     Q0 * a pow 2 * c + Q0 * c pow 3 + 2 * Q1 * a * c) /
   (a pow 2 + c pow 2) pow 2`
    by (qpat_x_assum `a pow 2 + c pow 2 <> 0` mp_tac >>
        qpat_x_assum `(a pow 2 + c pow 2) pow 2 <> 0` mp_tac >>
        rpt (pop_assum kall_tac) >> RealField.REAL_FIELD_TAC) >>
  pop_assum SUBST1_TAC >>
  MATCH_MP_TAC rint_exp_poly_trig >>
  qexistsl_tac [`a`, `c`, `-(P1 * a + Q1 * c) / (a pow 2 + c pow 2)`, `0`,
    `(P0 * a pow 2 * c + P0 * c pow 3 + 2 * P1 * a * c - Q0 * a pow 3 -
      Q0 * a * c pow 2 - Q1 * a pow 2 + Q1 * c pow 2) /
     (a pow 2 + c pow 2) pow 2`,
    `(P1 * c - Q1 * a) / (a pow 2 + c pow 2)`, `0`,
    `(R1 * a - T1 * c) / (a pow 2 + c pow 2)`, `0`,
    `(R0 * a pow 2 * c + R0 * c pow 3 - 2 * R1 * a * c + T0 * a pow 3 +
      T0 * a * c pow 2 - T1 * a pow 2 + T1 * c pow 2) /
     (a pow 2 + c pow 2) pow 2`,
    `(R1 * c + T1 * a) / (a pow 2 + c pow 2)`, `0`] >>
  ASM_REWRITE_TAC[] >> conj_tac >> rpt strip_tac >| [
    qpat_x_assum `!x. 0 < x ==> _` (qspec_then `x` mp_tac),
    qpat_x_assum `!x. x < 0 ==> _` (qspec_then `x` mp_tac)] >>
  ASM_REWRITE_TAC[] >> DISCH_THEN SUBST1_TAC >> AP_TERM_TAC >>
  qpat_x_assum `a pow 2 + c pow 2 <> 0` mp_tac >>
  qpat_x_assum `(a pow 2 + c pow 2) pow 2 <> 0` mp_tac >>
  rpt (pop_assum kall_tac) >> RealField.REAL_FIELD_TAC
QED

Theorem rint_exp_abs_cos:
  !(a:real) (c:real). 0 < a ==>
    rintegrable (\s:real. exp (-(a * abs s)) * cos (c * s)) /\
    rint (\s:real. exp (-(a * abs s)) * cos (c * s)) =
    2 * a / (a pow 2 + c pow 2)
Proof
  rpt gen_tac >> strip_tac >>
  `2 * a / (a pow 2 + c pow 2) =
   (a * (1 + 1) + c * (0 - 0)) / (a pow 2 + c pow 2) +
   ((a pow 2 - c pow 2) * (0 - 0) + 2 * a * c * (0 + 0)) /
   (a pow 2 + c pow 2) pow 2`
    by (rewrite_tac[REAL_SUB_REFL, REAL_MUL_RZERO, REAL_ADD_RID,
                    REAL_MUL_LZERO, real_div] >>
        rewrite_tac[GSYM real_div] >> AP_THM_TAC >> AP_TERM_TAC >>
        REAL_ARITH_TAC) >>
  pop_assum SUBST1_TAC >> MATCH_MP_TAC rint_exp_lin_trig >>
  ASM_REWRITE_TAC[] >> rpt conj_tac >| [
    bm_tac,
    rpt strip_tac >> BETA_TAC >>
    `abs x = x` by (qpat_x_assum `0 < x` mp_tac >> REAL_ARITH_TAC) >>
    pop_assum SUBST1_TAC >> REAL_ARITH_TAC,
    rpt strip_tac >> BETA_TAC >>
    `abs x = -x` by (qpat_x_assum `x < 0` mp_tac >> REAL_ARITH_TAC) >>
    pop_assum SUBST1_TAC >> rewrite_tac[REAL_MUL_RNEG, REAL_NEG_NEG] >>
    REAL_ARITH_TAC]
QED

Theorem rint_exp_abs_sin:
  !(a:real) (c:real). 0 < a ==>
    rintegrable (\s:real. exp (-(a * abs s)) * sin (c * s)) /\
    rint (\s:real. exp (-(a * abs s)) * sin (c * s)) = 0
Proof
  rpt gen_tac >> strip_tac >>
  `(0:real) =
   (a * (0 + 0) + c * (1 - 1)) / (a pow 2 + c pow 2) +
   ((a pow 2 - c pow 2) * (0 - 0) + 2 * a * c * (0 + 0)) /
   (a pow 2 + c pow 2) pow 2`
    by rewrite_tac[REAL_SUB_REFL, REAL_MUL_RZERO, REAL_ADD_RID,
                   REAL_MUL_LZERO, real_div] >>
  pop_assum SUBST1_TAC >> MATCH_MP_TAC rint_exp_lin_trig >>
  ASM_REWRITE_TAC[] >> rpt conj_tac >| [
    bm_tac,
    rpt strip_tac >> BETA_TAC >>
    `abs x = x` by (qpat_x_assum `0 < x` mp_tac >> REAL_ARITH_TAC) >>
    pop_assum SUBST1_TAC >> REAL_ARITH_TAC,
    rpt strip_tac >> BETA_TAC >>
    `abs x = -x` by (qpat_x_assum `x < 0` mp_tac >> REAL_ARITH_TAC) >>
    pop_assum SUBST1_TAC >> rewrite_tac[REAL_MUL_RNEG, REAL_NEG_NEG] >>
    REAL_ARITH_TAC]
QED

Theorem rint_exp_abs:
  !(a:real). 0 < a ==>
    rintegrable (\s:real. exp (-(a * abs s))) /\
    rint (\s:real. exp (-(a * abs s))) = 2 / a
Proof
  rpt gen_tac >> strip_tac >>
  `(\s:real. exp (-(a * abs s))) = (\s:real. exp (-(a * abs s)) * cos (0 * s))`
    by rewrite_tac[REAL_MUL_LZERO, COS_0, REAL_MUL_RID] >>
  pop_assum SUBST1_TAC >>
  `2 / a = 2 * a / (a pow 2 + 0 pow 2)`
    by (`a <> 0` by (pop_assum mp_tac >> REAL_ARITH_TAC) >>
        pop_assum mp_tac >> rpt (pop_assum kall_tac) >>
        RealField.REAL_FIELD_TAC) >>
  pop_assum SUBST1_TAC >> MATCH_MP_TAC rint_exp_abs_cos >>
  ASM_REWRITE_TAC[]
QED

Theorem rint_sq_exp_abs:
  !(a:real). 0 < a ==>
    rintegrable (\s:real. s pow 2 * exp (-(a * abs s))) /\
    rint (\s:real. s pow 2 * exp (-(a * abs s))) = 4 / a pow 3
Proof
  rpt gen_tac >> strip_tac >>
  `a <> 0` by (pop_assum mp_tac >> REAL_ARITH_TAC) >>
  `4 / a pow 3 = 2 / a pow 3 - -(2 / a pow 3)`
    by (pop_assum mp_tac >> rpt (pop_assum kall_tac) >>
        RealField.REAL_FIELD_TAC) >>
  pop_assum SUBST1_TAC >> MATCH_MP_TAC rint_exp_poly_trig >>
  qexistsl_tac [`a`, `0`, `-(2 / a pow 2)`, `-(1 / a)`, `0`, `0`, `0`,
                `-(2 / a pow 2)`, `1 / a`, `0`, `0`, `0`] >>
  ASM_REWRITE_TAC[] >>
  rewrite_tac[REAL_MUL_LZERO, COS_0, SIN_0, REAL_MUL_RZERO, REAL_ADD_RID,
              REAL_SUB_RZERO, REAL_MUL_RID] >>
  rpt conj_tac >| [
    bm_tac,
    rpt strip_tac >> BETA_TAC >>
    `abs x = x` by (qpat_x_assum `0 < x` mp_tac >> REAL_ARITH_TAC) >>
    pop_assum SUBST1_TAC >> qpat_x_assum `a <> 0` mp_tac >>
    rpt (pop_assum kall_tac) >> RealField.REAL_FIELD_TAC,
    rpt strip_tac >> BETA_TAC >>
    `abs x = -x` by (qpat_x_assum `x < 0` mp_tac >> REAL_ARITH_TAC) >>
    pop_assum SUBST1_TAC >> rewrite_tac[REAL_MUL_RNEG, REAL_NEG_NEG] >>
    qpat_x_assum `a <> 0` mp_tac >>
    rpt (pop_assum kall_tac) >> RealField.REAL_FIELD_TAC]
QED

val _ = export_theory();

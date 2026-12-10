(* ========================================================================= *)
(* Principal values of the Hilbert transform (PDE/Analysis/PrincipalValue)   *)
(* and the principal-value formula of level 3.5 of BlowupZoo.               *)
(*                                                                           *)
(* hilbertTruncation f x e = pi^-1 * int_{e < |t|} f (x - t) / t, the        *)
(* Bochner integral of Mathlib, is hilbert_truncation (lint of the integrand *)
(* extended by 0). HasHilbertPV f x h says that the truncated integrands are *)
(* integrable for e > 0 and hilbert_truncation f x e tends to h as e -> 0+.  *)
(* The formula for the derivative of the Poisson kernel is proved with an    *)
(* explicit antiderivative pv_anti of the truncated integrand on each half-  *)
(* line (improper gauge integrals, PDEImproperTheory).                       *)
(* ========================================================================= *)

open HolKernel Parse boolLib bossLib;
open realTheory realLib transcTheory limTheory pred_setTheory extrealTheory
     measureTheory borelTheory real_borelTheory lebesgueTheory
     sigma_algebraTheory lebesgue_measureTheory real_sigmaTheory
     real_topologyTheory derivativeTheory integrationTheory netsTheory
     PDECalculusTheory PDEFourierL2Theory PDEComplexIntTheory
     PDENonlinearHeatTheory PDEDeGregorioTheory PDEGeneralizedCLMTheory
     PDEImproperTheory;

val _ = new_theory "PDEPrincipalValue";

(* ------------------------------------------------------------------------- *)
(* hilbertTruncation and HasHilbertPV                                        *)
(* ------------------------------------------------------------------------- *)

(* PDE.Analysis.hilbertTruncation: pi^-1 * int_{e < |t|} f (x - t) / t.     *)
Definition hilbert_truncation_def:
  hilbert_truncation (f : real -> real) (x : real) (e : real) =
    inv pi * lint (\t. if e < abs t then f (x - t) / t else 0)
End

(* PDE.Analysis.HasHilbertPV f x h: the truncated integrands are integrable *)
(* for e > 0 and hilbertTruncation f x tends to h along (0, oo) at 0.        *)
Definition has_hilbert_pv_def:
  has_hilbert_pv (f : real -> real) (x : real) (h : real) <=>
    (!e. 0 < e ==> lintegrable (\t. if e < abs t then f (x - t) / t else 0)) /\
    tendsto_right_nhds (hilbert_truncation f x) 0 h
End

Theorem pv_integrand_cmul[local]:
  !(f : real -> real) (c : real) x e.
    (\t. if e < abs t then c * f (x - t) / t else 0) =
            (\t. c * (if e < abs t then f (x - t) / t else 0))
Proof
  rpt gen_tac >> CONV_TAC FUN_EQ_CONV >> gen_tac >> BETA_TAC >>
  COND_CASES_TAC >> rewrite_tac[real_div, REAL_MUL_ASSOC, REAL_MUL_RZERO]
QED

Theorem tendsto_right_nhds_cong[local]:
  !(f : real -> real) g a l. (!x. a < x ==> f x = g x) ==>
            (tendsto_right_nhds f a l <=> tendsto_right_nhds g a l)
Proof
  rw[tendsto_right_nhds_def] >> eq_tac >> rpt strip_tac >>
  first_x_assum (drule_then strip_assume_tac) >> qexists_tac `u` >>
  rw[] >> metis_tac[]
QED

Theorem tendsto_right_nhds_cmul[local]:
  !f a l (c : real). tendsto_right_nhds f a l ==>
            tendsto_right_nhds (\x. c * f x) a (c * l)
Proof
  rw[tendsto_right_nhds_def] >> Cases_on `c = 0`
  >- (qexists_tac `a + 1` >> rw[] >> REAL_ARITH_TAC) >>
  `0 < abs c` by metis_tac[ABS_NZ] >>
  `0 < e / abs c` by metis_tac[REAL_LT_DIV] >>
  first_x_assum (qspec_then `e / abs c` mp_tac) >> asm_rewrite_tac[] >>
  strip_tac >> qexists_tac `u` >> rpt strip_tac >- asm_rewrite_tac[] >>
  `abs (f x - l) < e / abs c` by metis_tac[] >>
  `c * f x - c * l = c * (f x - l)` by REAL_ARITH_TAC >>
  pop_assum SUBST1_TAC >> rewrite_tac[ABS_MUL] >>
  `abs c * abs (f x - l) < abs c * (e / abs c)` by metis_tac[REAL_LT_LMUL] >>
  `abs c * (e / abs c) = e`
    by (`abs c <> 0` by (qpat_x_assum `0 < abs c` mp_tac >> REAL_ARITH_TAC) >>
        pop_assum mp_tac >> rpt (pop_assum kall_tac) >> RealField.REAL_FIELD_TAC) >>
  metis_tac[]
QED

(* PDE.Analysis.HasHilbertPV.const_mul.                                      *)
Theorem has_hilbert_pv_const_mul:
  !f x h. has_hilbert_pv f x h ==> !c. has_hilbert_pv (\y. c * f y) x (c * h)
Proof
  rpt gen_tac >> rewrite_tac[has_hilbert_pv_def] >> BETA_TAC >> strip_tac >>
  gen_tac >> rewrite_tac[pv_integrand_cmul] >>
  `!e. 0 < e ==>
     lintegrable (\t. c * (if e < abs t then f (x - t) / t else 0)) /\
     hilbert_truncation (\y. c * f y) x e = c * hilbert_truncation f x e`
    by (gen_tac >> strip_tac >>
        `lintegrable (\t. if e < abs t then f (x - t) / t else 0)`
          by (first_x_assum MATCH_MP_TAC >> first_assum ACCEPT_TAC) >>
        drule_then (qspec_then `c` mp_tac) lint_cmul >> BETA_TAC >>
        strip_tac >> asm_rewrite_tac[hilbert_truncation_def] >> BETA_TAC >>
        rewrite_tac[pv_integrand_cmul] >>
        qpat_x_assum `lint _ = _` SUBST1_TAC >>
        simp[AC REAL_MUL_ASSOC REAL_MUL_COMM]) >>
  conj_tac >- (rpt strip_tac >> res_tac) >>
  `tendsto_right_nhds (hilbert_truncation (\y. c * f y) x) 0 (c * h) <=>
   tendsto_right_nhds (\e. c * hilbert_truncation f x e) 0 (c * h)`
    by (MATCH_MP_TAC tendsto_right_nhds_cong >> BETA_TAC >> rpt strip_tac >>
        res_tac) >>
  pop_assum SUBST1_TAC >> MATCH_MP_TAC tendsto_right_nhds_cmul >>
  first_assum ACCEPT_TAC
QED

Theorem hilbert_integrand_translate[local]:
  !(f : real -> real) a x e.
    (\t. if e < abs t then (\y. f (y - a)) (x - t) / t else 0) =
            (\t. if e < abs t then f ((x - a) - t) / t else 0)
Proof
  rpt gen_tac >> CONV_TAC FUN_EQ_CONV >> gen_tac >> BETA_TAC >>
  COND_CASES_TAC >> rewrite_tac[] >>
  AP_THM_TAC >> AP_TERM_TAC >> AP_TERM_TAC >> REAL_ARITH_TAC
QED

(* HasHilbertPV is invariant under translation.                             *)
Theorem has_hilbert_pv_translate:
  !f a x h. has_hilbert_pv f (x - a) h ==> has_hilbert_pv (\y. f (y - a)) x h
Proof
  rpt gen_tac >>
  `hilbert_truncation (\y. f (y - a)) x = hilbert_truncation f (x - a)`
    by (CONV_TAC FUN_EQ_CONV >>
        rewrite_tac[hilbert_truncation_def, hilbert_integrand_translate]) >>
  asm_rewrite_tac[has_hilbert_pv_def, hilbert_integrand_translate]
QED

(* DeGregorio.Fields.hasHilbertPV_translate.                                 *)
Theorem fields_has_hilbert_pv_translate:
  !fs x0 x t.
    has_hilbert_pv (\y. fs.vorticity y t) (x - x0)
      (lderiv (\y. fs.velocity y t) (x - x0)) ==>
    has_hilbert_pv (\y. (fields_translate fs x0).vorticity y t) x
      (lderiv (\y. (fields_translate fs x0).velocity y t) x)
Proof
  rpt strip_tac >>
  rewrite_tac[fields_translate_vorticity, fields_translate_velocity] >>
  qspecl_then [`\y. fs.velocity y t`, `x0`, `x`] mp_tac lderiv_comp_sub_const >>
  BETA_TAC >> disch_then SUBST1_TAC >>
  qspecl_then [`\y. fs.vorticity y t`, `x0`, `x`] mp_tac has_hilbert_pv_translate >>
  BETA_TAC >> disch_then MATCH_MP_TAC >> asm_rewrite_tac[]
QED

(* ------------------------------------------------------------------------- *)
(* Derivatives and continuity through Diff.DIFF_CONV                         *)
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

Theorem contl_of_diffl_imp[local]:
  !P f l x. (P ==> (f diffl l) x) ==> P ==> f contl x
Proof
  metis_tac[DIFF_CONT]
QED

Theorem contl_of_diffl[local]:
  !f l x. (f diffl l) x ==> f contl x
Proof
  metis_tac[DIFF_CONT]
QED

(* Reduces a goal f contl x, f a lambda term, to the side conditions of      *)
(* Diff.DIFF_CONV f at x.                                                    *)
fun contl_conv_tac (asl, w) =
  let
    val (cf, x) = dest_comb w
    val th = SPEC x (Diff.DIFF_CONV (rand cf))
  in
    if is_imp_only (concl th) then
      MATCH_MP_TAC (MATCH_MP contl_of_diffl_imp th) (asl, w)
    else ACCEPT_TAC (MATCH_MP contl_of_diffl th) (asl, w)
  end;

Theorem pow2_pos_nz[local]:
  !x : real. x <> 0 ==> 0 < x pow 2
Proof
  rpt strip_tac >> `0 < abs x` by metis_tac[ABS_NZ] >>
  `0 < abs x pow 2` by metis_tac[REAL_POW_LT] >> metis_tac[REAL_POW2_ABS]
QED

Theorem sq_add_pos[local]:
  !b y : real. 0 < b ==> 0 < b pow 2 + y pow 2
Proof
  rpt strip_tac >>
  `0 <= y pow 2` by rewrite_tac[REAL_LE_POW2] >>
  `0 < b pow 2` by (irule REAL_POW_LT >> asm_rewrite_tac[]) >>
  pop_assum mp_tac >> pop_assum mp_tac >> REAL_ARITH_TAC
QED

(* ------------------------------------------------------------------------- *)
(* The truncated integrals for the derivative of the Poisson kernel          *)
(* ------------------------------------------------------------------------- *)

(* An antiderivative of the truncated integrand: for t <> 0,                 *)
(* d/dt pv_anti b x t = -(2 b (x - t)) / (b^2 + (x - t)^2)^2 / t.            *)
Definition pv_anti_def:
  pv_anti (b : real) (x : real) (t : real) =
    b * x / (b pow 2 + x pow 2) pow 2 *
      (ln (b pow 2 + (x - t) pow 2) - ln (t pow 2)) +
    (x pow 2 - b pow 2) / (b pow 2 + x pow 2) pow 2 * atn ((x - t) / b) +
    -b / (b pow 2 + x pow 2) * ((2 * x - t) / (b pow 2 + (x - t) pow 2))
End

Theorem pv_anti_lambda[local]:
  !b x. pv_anti b x =
    \t. b * x / (b pow 2 + x pow 2) pow 2 *
          (ln (b pow 2 + (x - t) pow 2) - ln (t pow 2)) +
        (x pow 2 - b pow 2) / (b pow 2 + x pow 2) pow 2 * atn ((x - t) / b) +
        -b / (b pow 2 + x pow 2) * ((2 * x - t) / (b pow 2 + (x - t) pow 2))
Proof
  rpt gen_tac >> CONV_TAC FUN_EQ_CONV >> BETA_TAC >> rewrite_tac[pv_anti_def]
QED

Theorem pv_inv_one_add[local]:
  !b x t : real. b <> 0 ==> b pow 2 + (x - t) pow 2 <> 0 ==>
    inv (1 + ((x - t) / b) pow 2) = b pow 2 / (b pow 2 + (x - t) pow 2)
Proof
  rpt gen_tac >> RealField.REAL_FIELD_TAC
QED

Theorem pv_anti_deriv_eq[local]:
  !b x t : real. b <> 0 ==> t <> 0 ==> b pow 2 + (x - t) pow 2 <> 0 ==>
    b pow 2 + x pow 2 <> 0 ==>
    (inv (b pow 2 + (x - t) pow 2) * (2 * (x - t) * -1) -
     inv (t pow 2) * (2 * t)) * (b * x / (b pow 2 + x pow 2) pow 2) +
    b pow 2 / (b pow 2 + (x - t) pow 2) * (-1 * b / b pow 2) *
      ((x pow 2 - b pow 2) / (b pow 2 + x pow 2) pow 2) +
    (-1 * (b pow 2 + (x - t) pow 2) - 2 * (x - t) * -1 * (2 * x - t)) /
      (b pow 2 + (x - t) pow 2) pow 2 * (-b / (b pow 2 + x pow 2)) =
    -(2 * b * (x - t)) / (b pow 2 + (x - t) pow 2) pow 2 / t
Proof
  rpt gen_tac >> RealField.REAL_FIELD_TAC
QED

Theorem pv_anti_diffl[local]:
  !b x t : real. 0 < b /\ t <> 0 ==>
    (pv_anti b x diffl
       ((-(2 * b * (x - t)) / (b pow 2 + (x - t) pow 2) pow 2) / t)) t
Proof
  rpt strip_tac >> rewrite_tac[pv_anti_lambda] >>
  `b <> 0` by (qpat_x_assum `0 < b` mp_tac >> REAL_ARITH_TAC) >>
  `0 < b pow 2 + (x - t) pow 2` by metis_tac[sq_add_pos] >>
  `0 < b pow 2 + x pow 2` by metis_tac[sq_add_pos] >>
  `0 < t pow 2` by metis_tac[pow2_pos_nz] >>
  `b pow 2 + (x - t) pow 2 <> 0 /\ b pow 2 + x pow 2 <> 0`
    by (ntac 3 (pop_assum mp_tac) >> REAL_ARITH_TAC) >>
  diffl_conv_tac >> conj_tac >- asm_rewrite_tac[] >>
  CONV_TAC reduceLib.REDUCE_CONV >>
  rewrite_tac[REAL_MUL_LZERO, REAL_ADD_LID, POW_1, REAL_SUB_LZERO,
              REAL_SUB_RZERO, REAL_MUL_RID] >>
  drule_all pv_inv_one_add >> disch_then SUBST1_TAC >>
  irule pv_anti_deriv_eq >> asm_rewrite_tac[]
QED

Theorem pv_log_lim[local]:
  !b x : real. 0 < b ==>
    ((\t. ln (b pow 2 + (x - t) pow 2) - ln (t pow 2)) --> 0) at_posinfinity /\
    ((\t. ln (b pow 2 + (x - t) pow 2) - ln (t pow 2)) --> 0) at_neginfinity
Proof
  rpt gen_tac >> strip_tac >> MATCH_MP_TAC lim_inf_inv >>
  qexists_tac `\u. ln (b pow 2 * u pow 2 + (x * u - 1) pow 2)` >>
  BETA_TAC >> rpt conj_tac
  >- (contl_conv_tac >> simp[])
  >- simp[LN_1] >>
  rpt strip_tac >>
  `0 < t pow 2` by metis_tac[pow2_pos_nz] >>
  `0 < b pow 2 + (x - t) pow 2` by metis_tac[sq_add_pos] >>
  `b pow 2 * inv t pow 2 + (x * inv t - 1) pow 2 =
   (b pow 2 + (x - t) pow 2) / t pow 2`
    by (qpat_x_assum `t <> 0` mp_tac >> rpt (pop_assum kall_tac) >>
        RealField.REAL_FIELD_TAC) >>
  pop_assum SUBST1_TAC >> metis_tac[LN_DIV]
QED

Theorem pv_frac_lim[local]:
  !b x : real. 0 < b ==>
    ((\t. (2 * x - t) / (b pow 2 + (x - t) pow 2)) --> 0) at_posinfinity /\
    ((\t. (2 * x - t) / (b pow 2 + (x - t) pow 2)) --> 0) at_neginfinity
Proof
  rpt gen_tac >> strip_tac >> MATCH_MP_TAC lim_inf_inv >>
  qexists_tac `\u. u * (2 * x * u - 1) / (b pow 2 * u pow 2 + (x * u - 1) pow 2)` >>
  BETA_TAC >> rpt conj_tac
  >- (contl_conv_tac >> simp[])
  >- simp[] >>
  rpt strip_tac >>
  `0 < b pow 2 + (x - t) pow 2` by metis_tac[sq_add_pos] >>
  `b pow 2 + (x - t) pow 2 <> 0` by (pop_assum mp_tac >> REAL_ARITH_TAC) >>
  `b pow 2 * inv t pow 2 + (x * inv t - 1) pow 2 =
   (b pow 2 + (x - t) pow 2) / t pow 2`
    by (qpat_x_assum `t <> 0` mp_tac >> rpt (pop_assum kall_tac) >>
        RealField.REAL_FIELD_TAC) >>
  pop_assum SUBST1_TAC >>
  qpat_x_assum `t <> 0` mp_tac >> qpat_x_assum `_ + _ <> 0` mp_tac >>
  rpt (pop_assum kall_tac) >> RealField.REAL_FIELD_TAC
QED

Theorem pv_anti_lim_lin[local]:
  !b x net l.
    ((\t. ln (b pow 2 + (x - t) pow 2) - ln (t pow 2)) --> 0) net /\
    ((\t. atn ((x - t) / b)) --> l) net /\
    ((\t. (2 * x - t) / (b pow 2 + (x - t) pow 2)) --> 0) net ==>
    (pv_anti b x --> ((x pow 2 - b pow 2) / (b pow 2 + x pow 2) pow 2 * l)) net
Proof
  rpt strip_tac >>
  qspecl_then [`net`, `\t. ln (b pow 2 + (x - t) pow 2) - ln (t pow 2)`,
               `\t. atn ((x - t) / b)`,
               `\t. (2 * x - t) / (b pow 2 + (x - t) pow 2)`, `0`, `l`, `0`,
               `b * x / (b pow 2 + x pow 2) pow 2`,
               `(x pow 2 - b pow 2) / (b pow 2 + x pow 2) pow 2`,
               `-b / (b pow 2 + x pow 2)`] mp_tac lim_lin3 >>
  impl_tac >- asm_rewrite_tac[] >>
  rewrite_tac[pv_anti_lambda] >> BETA_TAC >>
  disch_then (fn th =>
    ACCEPT_TAC (REWRITE_RULE [REAL_MUL_RZERO, REAL_ADD_LID, REAL_ADD_RID] th))
QED

Theorem pv_anti_lim[local]:
  !b x. 0 < b ==>
    (pv_anti b x -->
       ((x pow 2 - b pow 2) / (b pow 2 + x pow 2) pow 2 * -(pi / 2)))
      at_posinfinity /\
    (pv_anti b x -->
       ((x pow 2 - b pow 2) / (b pow 2 + x pow 2) pow 2 * (pi / 2)))
      at_neginfinity
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`b`, `x`] mp_tac pv_log_lim >>
  qspecl_then [`b`, `x`] mp_tac pv_frac_lim >>
  qspecl_then [`x`, `b`] mp_tac atn_sub_div_lim >>
  asm_rewrite_tac[] >> rpt strip_tac >>
  MATCH_MP_TAC pv_anti_lim_lin >> asm_rewrite_tac[]
QED

Theorem two_mul_abs_le[local]:
  !b y : real. 0 < b ==> abs (-(2 * b * y) / (b pow 2 + y pow 2)) <= 1
Proof
  rpt strip_tac >>
  `0 < b pow 2 + y pow 2` by metis_tac[sq_add_pos] >>
  `b pow 2 + y pow 2 <> 0` by (pop_assum mp_tac >> REAL_ARITH_TAC) >>
  `abs (-(2 * b * y) / (b pow 2 + y pow 2)) =
   abs (2 * b * y) / abs (b pow 2 + y pow 2)`
    by (rewrite_tac[REAL_DIV_LNEG, ABS_NEG] >> metis_tac[ABS_DIV]) >>
  pop_assum SUBST1_TAC >>
  `abs (b pow 2 + y pow 2) = b pow 2 + y pow 2`
    by (rewrite_tac[ABS_REFL] >> qpat_x_assum `0 < _ + _` mp_tac >>
        REAL_ARITH_TAC) >>
  pop_assum SUBST1_TAC >>
  qpat_x_assum `0 < _ + _` (fn th => rewrite_tac[MATCH_MP REAL_LE_LDIV_EQ th]) >>
  `abs b = b` by (rewrite_tac[ABS_REFL] >> qpat_x_assum `0 < b` mp_tac >>
                  REAL_ARITH_TAC) >>
  asm_rewrite_tac[ABS_MUL, ABS_N] >>
  `0 <= (abs y - b) pow 2` by rewrite_tac[REAL_LE_POW2] >>
  `abs y pow 2 = y pow 2` by rewrite_tac[REAL_POW2_ABS] >>
  ntac 2 (pop_assum mp_tac) >> REAL_ARITH_TAC
QED

Theorem pv_integrand_bound[local]:
  !b y t d : real. 0 < b /\ 0 < d /\ d < abs t ==>
    abs (-(2 * b * y) / (b pow 2 + y pow 2) pow 2 / t) <=
    inv d * inv (b pow 2 + y pow 2)
Proof
  rpt strip_tac >>
  `0 < b pow 2 + y pow 2` by metis_tac[sq_add_pos] >>
  `b pow 2 + y pow 2 <> 0` by (pop_assum mp_tac >> REAL_ARITH_TAC) >>
  `0 < abs t`
    by (qpat_x_assum `0 < d` mp_tac >> qpat_x_assum `d < abs t` mp_tac >>
        REAL_ARITH_TAC) >>
  `t <> 0` by metis_tac[ABS_NZ] >>
  `-(2 * b * y) / (b pow 2 + y pow 2) pow 2 / t =
   (-(2 * b * y) / (b pow 2 + y pow 2)) * (inv (b pow 2 + y pow 2) * inv t)`
    by (qpat_x_assum `t <> 0` mp_tac >> qpat_x_assum `_ + _ <> 0` mp_tac >>
        rpt (pop_assum kall_tac) >> RealField.REAL_FIELD_TAC) >>
  pop_assum SUBST1_TAC >> rewrite_tac[ABS_MUL] >>
  `abs (inv (b pow 2 + y pow 2)) = inv (b pow 2 + y pow 2)`
    by (rewrite_tac[ABS_REFL] >> MATCH_MP_TAC REAL_LE_INV >>
        qpat_x_assum `0 < _ + _` mp_tac >> REAL_ARITH_TAC) >>
  pop_assum SUBST1_TAC >>
  `abs (inv t) = inv (abs t)` by metis_tac[ABS_INV] >>
  pop_assum SUBST1_TAC >>
  `inv (abs t) < inv d` by metis_tac[REAL_LT_INV] >>
  `0 <= inv (b pow 2 + y pow 2)`
    by (MATCH_MP_TAC REAL_LE_INV >>
        qpat_x_assum `0 < _ + _` mp_tac >> REAL_ARITH_TAC) >>
  `0 <= inv (abs t)`
    by (MATCH_MP_TAC REAL_LE_INV >>
        qpat_x_assum `0 < abs t` mp_tac >> REAL_ARITH_TAC) >>
  `inv (b pow 2 + y pow 2) * inv (abs t) <=
   inv (b pow 2 + y pow 2) * inv d`
    by (MATCH_MP_TAC REAL_LE_LMUL_IMP >> asm_rewrite_tac[] >>
        qpat_x_assum `inv (abs t) < _` mp_tac >> REAL_ARITH_TAC) >>
  `abs (-(2 * b * y) / (b pow 2 + y pow 2)) <= 1` by metis_tac[two_mul_abs_le] >>
  `inv d * inv (b pow 2 + y pow 2) = 1 * (inv (b pow 2 + y pow 2) * inv d)`
    by REAL_ARITH_TAC >>
  pop_assum SUBST1_TAC >> MATCH_MP_TAC REAL_LE_MUL2 >>
  asm_rewrite_tac[ABS_POS] >> MATCH_MP_TAC REAL_LE_MUL >> asm_rewrite_tac[]
QED

Theorem pv_majorant_integral[local]:
  !b x d : real. 0 < b /\ 0 < d ==>
    ((\t. inv d * inv (b pow 2 + (x - t) pow 2)) has_integral
     (inv d * -inv b * -(pi / 2) - inv d * -inv b * (pi / 2))) UNIV
Proof
  rpt strip_tac >> MATCH_MP_TAC has_integral_univ >>
  qexists_tac `\t. inv d * -inv b * atn ((x - t) / b)` >>
  `b <> 0` by (qpat_x_assum `0 < b` mp_tac >> REAL_ARITH_TAC) >>
  qspecl_then [`x`, `b`] mp_tac atn_sub_div_lim >> asm_rewrite_tac[] >>
  strip_tac >> rpt conj_tac
  >- (gen_tac >> BETA_TAC >>
      `0 < b pow 2 + (x - x') pow 2` by metis_tac[sq_add_pos] >>
      `b pow 2 + (x - x') pow 2 <> 0`
        by (pop_assum mp_tac >> REAL_ARITH_TAC) >>
      `d <> 0` by (qpat_x_assum `0 < d` mp_tac >> REAL_ARITH_TAC) >>
      diffl_conv_tac >> conj_tac >- asm_rewrite_tac[] >>
      CONV_TAC reduceLib.REDUCE_CONV >>
      rewrite_tac[REAL_MUL_LZERO, REAL_ADD_LID, REAL_SUB_LZERO,
                  REAL_SUB_RZERO, REAL_MUL_RID] >>
      drule_all pv_inv_one_add >> disch_then SUBST1_TAC >>
      qpat_x_assum `d <> 0` mp_tac >> qpat_x_assum `b <> 0` mp_tac >>
      qpat_x_assum `_ + _ <> 0` mp_tac >> rpt (pop_assum kall_tac) >>
      RealField.REAL_FIELD_TAC) >>
  HO_MATCH_MP_TAC LIM_CMUL >> asm_rewrite_tac[]
QED

Theorem pv_halves_add[local]:
  !(g : real -> real) d t. 0 < d ==>
    (if d < t then g t else 0) + (if t < -d then g t else 0) =
    (if d < abs t then g t else 0)
Proof
  rpt strip_tac >>
  `d < abs t <=> d < t \/ t < -d` by REAL_ARITH_TAC >>
  `~(d < t /\ t < -d)`
    by (qpat_x_assum `0 < d` mp_tac >> REAL_ARITH_TAC) >>
  Cases_on `d < t` >> Cases_on `t < -d` >> fs[]
QED

Theorem pv_trunc_from_halves[local]:
  !g G d Lp Lm m w.
    0 < d /\ (!t. t <> 0 ==> (G diffl g t) t) /\
    (G --> Lp) at_posinfinity /\ (G --> Lm) at_neginfinity /\
    (\t. if d < abs t then g t else 0) IN borel_measurable borel /\
    (!t. abs (if d < abs t then g t else 0) <= m t) /\
    (m has_integral w) UNIV ==>
    lintegrable (\t. if d < abs t then g t else 0) /\
    lint (\t. if d < abs t then g t else 0) = (Lp - G d) + (G (-d) - Lm)
Proof
  rpt gen_tac >> strip_tac >>
  MATCH_MP_TAC lint_has_integral_bound >> qexistsl_tac [`m`, `w`] >>
  BETA_TAC >> asm_rewrite_tac[] >>
  `((\t. if d < t then g t else 0) has_integral (Lp - G d)) UNIV`
    by (MATCH_MP_TAC has_integral_right_half >> asm_rewrite_tac[] >>
        rpt strip_tac >> first_x_assum MATCH_MP_TAC >>
        qpat_x_assum `0 < d` mp_tac >> qpat_x_assum `d <= _` mp_tac >>
        REAL_ARITH_TAC) >>
  `((\t. if t < -d then g t else 0) has_integral (G (-d) - Lm)) UNIV`
    by (MATCH_MP_TAC has_integral_left_half >> asm_rewrite_tac[] >>
        rpt strip_tac >> first_x_assum MATCH_MP_TAC >>
        qpat_x_assum `0 < d` mp_tac >> qpat_x_assum `_ <= -d` mp_tac >>
        REAL_ARITH_TAC) >>
  `(\t. if d < abs t then g t else 0) =
   (\t. (\t. if d < t then g t else 0) t + (\t. if t < -d then g t else 0) t)`
    by (CONV_TAC FUN_EQ_CONV >> gen_tac >> BETA_TAC >> CONV_TAC SYM_CONV >>
        MATCH_MP_TAC pv_halves_add >> first_assum ACCEPT_TAC) >>
  pop_assum SUBST1_TAC >> MATCH_MP_TAC HAS_INTEGRAL_ADD >> asm_rewrite_tac[]
QED

Theorem pv_trunc_integral[local]:
  !b x d. 0 < b /\ 0 < d ==>
    lintegrable (\t. if d < abs t then
                       -(2 * b * (x - t)) / (b pow 2 + (x - t) pow 2) pow 2 / t
                     else 0) /\
    lint (\t. if d < abs t then
                -(2 * b * (x - t)) / (b pow 2 + (x - t) pow 2) pow 2 / t
              else 0) =
    ((x pow 2 - b pow 2) / (b pow 2 + x pow 2) pow 2 * -(pi / 2) -
     pv_anti b x d) +
    (pv_anti b x (-d) -
     (x pow 2 - b pow 2) / (b pow 2 + x pow 2) pow 2 * (pi / 2))
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`\t. -(2 * b * (x - t)) / (b pow 2 + (x - t) pow 2) pow 2 / t`,
               `pv_anti b x`, `d`,
               `(x pow 2 - b pow 2) / (b pow 2 + x pow 2) pow 2 * -(pi / 2)`,
               `(x pow 2 - b pow 2) / (b pow 2 + x pow 2) pow 2 * (pi / 2)`,
               `\t. inv d * inv (b pow 2 + (x - t) pow 2)`,
               `inv d * -inv b * -(pi / 2) - inv d * -inv b * (pi / 2)`]
    mp_tac pv_trunc_from_halves >>
  BETA_TAC >> disch_then MATCH_MP_TAC >>
  qspecl_then [`b`, `x`] mp_tac pv_anti_lim >> asm_rewrite_tac[] >>
  strip_tac >> asm_rewrite_tac[] >> rpt conj_tac
  >- (rpt strip_tac >> MATCH_MP_TAC pv_anti_diffl >> asm_rewrite_tac[])
  >- (qspecl_then [`\y. -(2 * b * y) / (b pow 2 + y pow 2) pow 2`, `x`, `d`]
        mp_tac pv_integrand_borel >>
      BETA_TAC >> disch_then MATCH_MP_TAC >> gen_tac >> contl_conv_tac >>
      `0 < b pow 2 + y pow 2` by metis_tac[sq_add_pos] >>
      `0 < (b pow 2 + y pow 2) pow 2` by metis_tac[REAL_POW_LT] >>
      pop_assum mp_tac >> REAL_ARITH_TAC)
  >- (gen_tac >> COND_CASES_TAC
      >- (MATCH_MP_TAC pv_integrand_bound >> asm_rewrite_tac[]) >>
      rewrite_tac[ABS_0] >> MATCH_MP_TAC REAL_LE_MUL >> conj_tac >>
      MATCH_MP_TAC REAL_LE_INV
      >- (qpat_x_assum `0 < d` mp_tac >> REAL_ARITH_TAC) >>
      `0 < b pow 2 + (x - t) pow 2` by metis_tac[sq_add_pos] >>
      pop_assum mp_tac >> REAL_ARITH_TAC) >>
  MATCH_MP_TAC pv_majorant_integral >> asm_rewrite_tac[]
QED

(* ------------------------------------------------------------------------- *)
(* The limit e -> 0+ (PDE.Analysis.hasHilbertPV_deriv_poisson)               *)
(* ------------------------------------------------------------------------- *)

Definition pv_anti0_def:
  pv_anti0 (b : real) (x : real) (t : real) =
    b * x / (b pow 2 + x pow 2) pow 2 * ln (b pow 2 + (x - t) pow 2) +
    (x pow 2 - b pow 2) / (b pow 2 + x pow 2) pow 2 * atn ((x - t) / b) +
    -b / (b pow 2 + x pow 2) * ((2 * x - t) / (b pow 2 + (x - t) pow 2))
End

Theorem pv_anti0_lambda[local]:
  !b x. pv_anti0 b x =
    \t. b * x / (b pow 2 + x pow 2) pow 2 * ln (b pow 2 + (x - t) pow 2) +
        (x pow 2 - b pow 2) / (b pow 2 + x pow 2) pow 2 * atn ((x - t) / b) +
        -b / (b pow 2 + x pow 2) * ((2 * x - t) / (b pow 2 + (x - t) pow 2))
Proof
  rpt gen_tac >> CONV_TAC FUN_EQ_CONV >> BETA_TAC >> rewrite_tac[pv_anti0_def]
QED

Theorem pv_anti_neg_sub[local]:
  !b x d. pv_anti b x (-d) - pv_anti b x d = pv_anti0 b x (-d) - pv_anti0 b x d
Proof
  rpt gen_tac >> rewrite_tac[pv_anti_def, pv_anti0_def] >>
  `(-d) pow 2 = d pow 2` by REAL_ARITH_TAC >>
  pop_assum SUBST1_TAC >> REAL_ARITH_TAC
QED

Theorem pv_anti0_contl[local]:
  !b x. 0 < b ==> pv_anti0 b x contl 0
Proof
  rpt strip_tac >> rewrite_tac[pv_anti0_lambda] >>
  `0 < b pow 2 + (x - 0) pow 2` by metis_tac[sq_add_pos] >>
  `b pow 2 + (x - 0) pow 2 <> 0 /\ b <> 0`
    by (ntac 2 (pop_assum mp_tac) >> REAL_ARITH_TAC) >>
  contl_conv_tac >> asm_rewrite_tac[]
QED

Theorem pv_alg[local]:
  !p c A B : real. p <> 0 ==>
    inv p * ((c * -(p / 2) - A) + (B - c * (p / 2))) - -c = inv p * (B - A)
Proof
  rpt gen_tac >> RealField.REAL_FIELD_TAC
QED

Theorem pv_trunc_sub[local]:
  !b x d. 0 < b /\ 0 < d ==>
    inv pi * lint (\t. if d < abs t then
                         -(2 * b * (x - t)) / (b pow 2 + (x - t) pow 2) pow 2 / t
                       else 0) -
    (b pow 2 - x pow 2) / (b pow 2 + x pow 2) pow 2 =
    inv pi * (pv_anti0 b x (-d) - pv_anti0 b x d)
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`b`, `x`, `d`] mp_tac pv_trunc_integral >> asm_rewrite_tac[] >>
  disch_then (SUBST1_TAC o CONJUNCT2) >>
  rewrite_tac[GSYM pv_anti_neg_sub] >>
  `(b pow 2 - x pow 2) / (b pow 2 + x pow 2) pow 2 =
   -((x pow 2 - b pow 2) / (b pow 2 + x pow 2) pow 2)`
    by (rewrite_tac[real_div] >> REAL_ARITH_TAC) >>
  pop_assum SUBST1_TAC >> MATCH_MP_TAC pv_alg >>
  mp_tac PI_POS >> REAL_ARITH_TAC
QED

Theorem tendsto_right_pv[local]:
  !(H : real -> real) (G0 : real -> real) (l : real).
    G0 contl 0 /\ (!d. 0 < d ==> H d - l = inv pi * (G0 (-d) - G0 d)) ==>
    tendsto_right_nhds H 0 l
Proof
  rpt gen_tac >> strip_tac >> rewrite_tac[tendsto_right_nhds_def] >>
  qx_gen_tac `e` >> strip_tac >>
  `0 < pi` by rewrite_tac[PI_POS] >>
  `0 < e * pi / 2`
    by (MATCH_MP_TAC REAL_LT_DIV >> conj_tac
        >- (MATCH_MP_TAC REAL_LT_MUL >> asm_rewrite_tac[]) >>
        REAL_ARITH_TAC) >>
  qpat_x_assum `G0 contl 0` (fn th => mp_tac (MATCH_MP contl_eps th)) >>
  disch_then (qspec_then `e * pi / 2` mp_tac) >> asm_rewrite_tac[] >>
  disch_then (qx_choose_then `u` strip_assume_tac) >>
  qexists_tac `u` >> asm_rewrite_tac[] >> qx_gen_tac `d` >> strip_tac >>
  `H d - l = inv pi * (G0 (-d) - G0 d)` by metis_tac[] >>
  pop_assum SUBST1_TAC >>
  `abs (-d - 0) < u /\ abs (d - 0) < u`
    by (qpat_x_assum `0 < d` mp_tac >> qpat_x_assum `d < u` mp_tac >>
        REAL_ARITH_TAC) >>
  `abs (G0 (-d) - G0 0) < e * pi / 2 /\ abs (G0 d - G0 0) < e * pi / 2`
    by metis_tac[] >>
  `abs (G0 (-d) - G0 d) < e * pi` by (ntac 2 (pop_assum mp_tac) >> REAL_ARITH_TAC) >>
  rewrite_tac[ABS_MUL] >>
  `abs (inv pi) = inv pi`
    by (rewrite_tac[ABS_REFL] >> MATCH_MP_TAC REAL_LE_INV >>
        qpat_x_assum `0 < pi` mp_tac >> REAL_ARITH_TAC) >>
  pop_assum SUBST1_TAC >>
  `inv pi * abs (G0 (-d) - G0 d) = abs (G0 (-d) - G0 d) / pi`
    by (rewrite_tac[real_div] >> MATCH_ACCEPT_TAC REAL_MUL_COMM) >>
  pop_assum SUBST1_TAC >>
  qpat_x_assum `0 < pi` (fn th => rewrite_tac[MATCH_MP REAL_LT_LDIV_EQ th]) >>
  first_assum ACCEPT_TAC
QED

(* PDE.Analysis.hasHilbertPV_deriv_poisson.                                  *)
Theorem has_hilbert_pv_deriv_poisson:
  !e. 0 < e ==>
    !x. has_hilbert_pv (\y. -(2 * e * y) / (e pow 2 + y pow 2) pow 2) x
          ((e pow 2 - x pow 2) / (e pow 2 + x pow 2) pow 2)
Proof
  rpt strip_tac >> rewrite_tac[has_hilbert_pv_def] >> BETA_TAC >> conj_tac
  >- (rpt strip_tac >> irule (cj 1 pv_trunc_integral) >> asm_rewrite_tac[]) >>
  MATCH_MP_TAC tendsto_right_pv >> qexists_tac `pv_anti0 e x` >>
  conj_tac >- (MATCH_MP_TAC pv_anti0_contl >> first_assum ACCEPT_TAC) >>
  rpt strip_tac >> rewrite_tac[hilbert_truncation_def] >> BETA_TAC >>
  MATCH_MP_TAC pv_trunc_sub >> asm_rewrite_tac[]
QED

(* ------------------------------------------------------------------------- *)
(* int (x / (e^2 + x^2))^2 = pi / (2 e)                                      *)
(* ------------------------------------------------------------------------- *)

Theorem sq_frac_lim[local]:
  !e : real. 0 < e ==>
    ((\t. t / (2 * (t pow 2 + e pow 2))) --> 0) at_posinfinity /\
    ((\t. t / (2 * (t pow 2 + e pow 2))) --> 0) at_neginfinity
Proof
  rpt gen_tac >> strip_tac >> MATCH_MP_TAC lim_inf_inv >>
  qexists_tac `\u. u / (2 * (1 + e pow 2 * u pow 2))` >>
  BETA_TAC >> rpt conj_tac
  >- (contl_conv_tac >> simp[])
  >- simp[] >>
  rpt strip_tac >>
  `0 < e pow 2 + t pow 2` by metis_tac[sq_add_pos] >>
  `t pow 2 + e pow 2 <> 0` by (pop_assum mp_tac >> REAL_ARITH_TAC) >>
  `1 + e pow 2 * inv t pow 2 = (t pow 2 + e pow 2) / t pow 2`
    by (qpat_x_assum `t <> 0` mp_tac >> rpt (pop_assum kall_tac) >>
        RealField.REAL_FIELD_TAC) >>
  pop_assum SUBST1_TAC >>
  qpat_x_assum `t <> 0` mp_tac >> qpat_x_assum `_ + _ <> 0` mp_tac >>
  rpt (pop_assum kall_tac) >> RealField.REAL_FIELD_TAC
QED

Theorem sq_conj_anti_diffl[local]:
  !e t : real. 0 < e ==>
    ((\t. inv (2 * e) * atn (t / e) - t / (2 * (t pow 2 + e pow 2))) diffl
       (\x. (x / (e pow 2 + x pow 2)) pow 2) t) t
Proof
  rpt strip_tac >> BETA_TAC >>
  `e <> 0` by (qpat_x_assum `0 < e` mp_tac >> REAL_ARITH_TAC) >>
  `0 < e pow 2 + t pow 2` by metis_tac[sq_add_pos] >>
  `e pow 2 + t pow 2 <> 0` by (pop_assum mp_tac >> REAL_ARITH_TAC) >>
  `t pow 2 + e pow 2 <> 0` by (qpat_x_assum `0 < _` mp_tac >> REAL_ARITH_TAC) >>
  `2 * (t pow 2 + e pow 2) <> (0 : real)`
    by (qpat_x_assum `0 < _ + _` mp_tac >> REAL_ARITH_TAC) >>
  `inv (1 + (t / e) pow 2) = e pow 2 / (e pow 2 + t pow 2)`
    by (qpat_x_assum `e <> 0` mp_tac >> qpat_x_assum `e pow 2 + _ <> 0` mp_tac >>
        rpt (pop_assum kall_tac) >> RealField.REAL_FIELD_TAC) >>
  diffl_conv_tac >> conj_tac >- asm_rewrite_tac[] >>
  CONV_TAC reduceLib.REDUCE_CONV >> pop_assum SUBST1_TAC >>
  qpat_x_assum `e <> 0` mp_tac >> qpat_x_assum `e pow 2 + _ <> 0` mp_tac >>
  qpat_x_assum `t pow 2 + _ <> 0` mp_tac >> rpt (pop_assum kall_tac) >>
  RealField.REAL_FIELD_TAC
QED

Theorem sq_conj_anti_lim[local]:
  !e : real. 0 < e ==>
    ((\t. inv (2 * e) * atn (t / e) - t / (2 * (t pow 2 + e pow 2))) -->
       (inv (2 * e) * (pi / 2) - 0)) at_posinfinity /\
    ((\t. inv (2 * e) * atn (t / e) - t / (2 * (t pow 2 + e pow 2))) -->
       (inv (2 * e) * -(pi / 2) - 0)) at_neginfinity
Proof
  rpt gen_tac >> strip_tac >>
  qspec_then `e` mp_tac atn_div_lim >> qspec_then `e` mp_tac sq_frac_lim >>
  asm_rewrite_tac[] >> rpt strip_tac >> HO_MATCH_MP_TAC LIM_SUB >>
  asm_rewrite_tac[] >> HO_MATCH_MP_TAC LIM_CMUL >> asm_rewrite_tac[]
QED

(* PDE.Analysis.integral_sq_conjugate_poisson, with the integrability that   *)
(* the Lean proof establishes on the way.                                    *)
Theorem integral_sq_conjugate_poisson_lintegrable:
  !e. 0 < e ==>
    lintegrable (\x. (x / (e pow 2 + x pow 2)) pow 2) /\
    lint (\x. (x / (e pow 2 + x pow 2)) pow 2) = pi / (2 * e)
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`\x. (x / (e pow 2 + x pow 2)) pow 2`,
               `\t. inv (2 * e) * atn (t / e) - t / (2 * (t pow 2 + e pow 2))`,
               `inv (2 * e) * (pi / 2) - 0`, `inv (2 * e) * -(pi / 2) - 0`]
    mp_tac lint_antideriv_pos >>
  impl_tac
  >- (rpt conj_tac
      >- (gen_tac >> MATCH_MP_TAC sq_conj_anti_diffl >> first_assum ACCEPT_TAC)
      >- (gen_tac >> BETA_TAC >> rewrite_tac[REAL_LE_POW2])
      >- (gen_tac >> contl_conv_tac >>
          `0 < e pow 2 + t pow 2` by metis_tac[sq_add_pos] >>
          pop_assum mp_tac >> REAL_ARITH_TAC) >>
      metis_tac[sq_conj_anti_lim]) >>
  strip_tac >> asm_rewrite_tac[] >>
  `e <> 0` by (qpat_x_assum `0 < e` mp_tac >> REAL_ARITH_TAC) >>
  pop_assum mp_tac >> rpt (pop_assum kall_tac) >> RealField.REAL_FIELD_TAC
QED

Theorem integral_sq_conjugate_poisson:
  !e. 0 < e ==> lint (\x. (x / (e pow 2 + x pow 2)) pow 2) = pi / (2 * e)
Proof
  metis_tac[integral_sq_conjugate_poisson_lintegrable]
QED

(* A translate of a nonnegative continuous function with an antiderivative   *)
(* and limits at +-infinity is integrable, with the same integral.           *)
Theorem lint_antideriv_pos_translate:
  !g G Lp Lm c. (!t. (G diffl g t) t) /\ (!t. 0 <= g t) /\ (!t. g contl t) /\
                (G --> Lp) at_posinfinity /\ (G --> Lm) at_neginfinity ==>
                lintegrable (\x. g (x - c)) /\ lint (\x. g (x - c)) = Lp - Lm
Proof
  rpt gen_tac >> strip_tac >> MATCH_MP_TAC lint_antideriv_pos >>
  qexists_tac `\t. G (t - c)` >> BETA_TAC >> rpt conj_tac
  >- (gen_tac >> MATCH_MP_TAC diffl_comp_sub_const >> asm_rewrite_tac[])
  >- asm_rewrite_tac[]
  >- (gen_tac >> HO_MATCH_MP_TAC CONT_COMPOSE >> BETA_TAC >>
      asm_rewrite_tac[] >> contl_conv_tac)
  >- (MATCH_MP_TAC (cj 1 lim_translate) >> asm_rewrite_tac[]) >>
  MATCH_MP_TAC (cj 2 lim_translate) >> asm_rewrite_tac[]
QED

(* The same integral for the translate by x0.                                *)
Theorem integral_sq_conjugate_poisson_translate:
  !e x0. 0 < e ==>
    lintegrable (\x. ((x - x0) / (e pow 2 + (x - x0) pow 2)) pow 2) /\
    lint (\x. ((x - x0) / (e pow 2 + (x - x0) pow 2)) pow 2) = pi / (2 * e)
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`\x. (x / (e pow 2 + x pow 2)) pow 2`,
               `\t. inv (2 * e) * atn (t / e) - t / (2 * (t pow 2 + e pow 2))`,
               `inv (2 * e) * (pi / 2) - 0`, `inv (2 * e) * -(pi / 2) - 0`, `x0`]
    mp_tac lint_antideriv_pos_translate >>
  impl_tac
  >- (rpt conj_tac
      >- (gen_tac >> MATCH_MP_TAC sq_conj_anti_diffl >> first_assum ACCEPT_TAC)
      >- (gen_tac >> BETA_TAC >> rewrite_tac[REAL_LE_POW2])
      >- (gen_tac >> contl_conv_tac >>
          `0 < e pow 2 + t pow 2` by metis_tac[sq_add_pos] >>
          pop_assum mp_tac >> REAL_ARITH_TAC) >>
      metis_tac[sq_conj_anti_lim]) >>
  BETA_TAC >> strip_tac >> asm_rewrite_tac[] >>
  `e <> 0` by (qpat_x_assum `0 < e` mp_tac >> REAL_ARITH_TAC) >>
  pop_assum mp_tac >> rpt (pop_assum kall_tac) >> RealField.REAL_FIELD_TAC
QED

(* ------------------------------------------------------------------------- *)
(* int 1 / (x^2 + b^2)^2 = pi / (2 b^3) and                                  *)
(* int (x - x0)^2 / (b^2 + (x - x0)^2)^4 = pi / (16 b^5)                     *)
(* ------------------------------------------------------------------------- *)

(* 0 < products and powers of positive terms, and <> 0 of such terms.        *)
val pos_tac =
  rpt (FIRST [MATCH_MP_TAC REAL_LT_MUL >> conj_tac, MATCH_MP_TAC REAL_POW_LT]) >>
  FIRST [first_assum ACCEPT_TAC, REAL_ARITH_TAC];
val nz_tac = rpt conj_tac >> MATCH_MP_TAC REAL_POS_NZ >> pos_tac;

Theorem inv_sq_antideriv[local]:
  !b t : real. 0 < b ==>
    ((\t. t / (2 * b pow 2 * (t pow 2 + b pow 2)) +
          inv (2 * b pow 3) * atn (t / b)) diffl
       (\x. 1 / (x pow 2 + b pow 2) pow 2) t) t
Proof
  rpt strip_tac >> BETA_TAC >>
  `0 < t pow 2 + b pow 2 /\ 0 < b pow 2 + t pow 2`
    by metis_tac[sq_add_pos, REAL_ADD_SYM] >>
  `b <> 0 /\ t pow 2 + b pow 2 <> 0 /\ b pow 2 + t pow 2 <> 0` by nz_tac >>
  `inv (1 + (t / b) pow 2) = b pow 2 / (b pow 2 + t pow 2)`
    by (qpat_x_assum `b <> 0` mp_tac >>
        qpat_x_assum `b pow 2 + t pow 2 <> 0` mp_tac >>
        rpt (pop_assum kall_tac) >> RealField.REAL_FIELD_TAC) >>
  diffl_conv_tac >> conj_tac >- (asm_rewrite_tac[] >> nz_tac) >>
  asm_rewrite_tac[] >> CONV_TAC reduceLib.REDUCE_CONV >>
  qpat_x_assum `b <> 0` mp_tac >> qpat_x_assum `b pow 2 + t pow 2 <> 0` mp_tac >>
  qpat_x_assum `t pow 2 + b pow 2 <> 0` mp_tac >>
  rpt (pop_assum kall_tac) >> RealField.REAL_FIELD_TAC
QED

Theorem inv_sq_frac_lim[local]:
  !b : real. 0 < b ==>
    ((\t. t / (2 * b pow 2 * (t pow 2 + b pow 2))) --> 0) at_posinfinity /\
    ((\t. t / (2 * b pow 2 * (t pow 2 + b pow 2))) --> 0) at_neginfinity
Proof
  rpt gen_tac >> strip_tac >> MATCH_MP_TAC lim_inf_inv >>
  `b <> 0` by (qpat_x_assum `0 < b` mp_tac >> REAL_ARITH_TAC) >>
  qexists_tac `\u. u / (2 * b pow 2 * (1 + b pow 2 * u pow 2))` >>
  BETA_TAC >> rpt conj_tac
  >- (contl_conv_tac >> simp[])
  >- simp[] >>
  rpt strip_tac >>
  `0 < b pow 2 + t pow 2` by metis_tac[sq_add_pos] >>
  `t pow 2 + b pow 2 <> 0` by (pop_assum mp_tac >> REAL_ARITH_TAC) >>
  `1 + b pow 2 * inv t pow 2 = (t pow 2 + b pow 2) / t pow 2`
    by (qpat_x_assum `t <> 0` mp_tac >> rpt (pop_assum kall_tac) >>
        RealField.REAL_FIELD_TAC) >>
  pop_assum SUBST1_TAC >>
  qpat_x_assum `t <> 0` mp_tac >> qpat_x_assum `_ + _ <> 0` mp_tac >>
  qpat_x_assum `b <> 0` mp_tac >>
  rpt (pop_assum kall_tac) >> RealField.REAL_FIELD_TAC
QED

Theorem inv_sq_anti_lim[local]:
  !b : real. 0 < b ==>
    ((\t. t / (2 * b pow 2 * (t pow 2 + b pow 2)) +
          inv (2 * b pow 3) * atn (t / b)) -->
       (0 + inv (2 * b pow 3) * (pi / 2))) at_posinfinity /\
    ((\t. t / (2 * b pow 2 * (t pow 2 + b pow 2)) +
          inv (2 * b pow 3) * atn (t / b)) -->
       (0 + inv (2 * b pow 3) * -(pi / 2))) at_neginfinity
Proof
  rpt gen_tac >> strip_tac >>
  qspec_then `b` mp_tac atn_div_lim >> qspec_then `b` mp_tac inv_sq_frac_lim >>
  asm_rewrite_tac[] >> rpt strip_tac >> HO_MATCH_MP_TAC LIM_ADD >>
  asm_rewrite_tac[] >> HO_MATCH_MP_TAC LIM_CMUL >> asm_rewrite_tac[]
QED

(* The integral of the square of the Poisson kernel, without 1 / pi^2.      *)
Theorem integral_inv_sq_poisson:
  !b. 0 < b ==>
    lintegrable (\x. 1 / (x pow 2 + b pow 2) pow 2) /\
    lint (\x. 1 / (x pow 2 + b pow 2) pow 2) = pi / (2 * b pow 3)
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`\x. 1 / (x pow 2 + b pow 2) pow 2`,
               `\t. t / (2 * b pow 2 * (t pow 2 + b pow 2)) +
                    inv (2 * b pow 3) * atn (t / b)`,
               `0 + inv (2 * b pow 3) * (pi / 2)`,
               `0 + inv (2 * b pow 3) * -(pi / 2)`]
    mp_tac lint_antideriv_pos >>
  impl_tac
  >- (rpt conj_tac
      >- (gen_tac >> MATCH_MP_TAC inv_sq_antideriv >> first_assum ACCEPT_TAC)
      >- (gen_tac >> BETA_TAC >> MATCH_MP_TAC REAL_LE_DIV >>
          rewrite_tac[REAL_LE_POW2] >> REAL_ARITH_TAC)
      >- (gen_tac >> contl_conv_tac >>
          MATCH_MP_TAC REAL_POS_NZ >> MATCH_MP_TAC REAL_POW_LT >>
          metis_tac[sq_add_pos, REAL_ADD_SYM]) >>
      metis_tac[inv_sq_anti_lim]) >>
  strip_tac >> asm_rewrite_tac[] >>
  `b <> 0` by (qpat_x_assum `0 < b` mp_tac >> REAL_ARITH_TAC) >>
  pop_assum mp_tac >> rpt (pop_assum kall_tac) >> RealField.REAL_FIELD_TAC
QED

Theorem quart_antideriv[local]:
  !b t : real. 0 < b ==>
    ((\t. -t / (6 * (t pow 2 + b pow 2) pow 3) +
          t / (24 * b pow 2 * (t pow 2 + b pow 2) pow 2) +
          t / (16 * b pow 4 * (t pow 2 + b pow 2)) +
          inv (16 * b pow 5) * atn (t / b)) diffl
       (\t. t pow 2 / (b pow 2 + t pow 2) pow 4) t) t
Proof
  rpt strip_tac >> BETA_TAC >>
  `0 < t pow 2 + b pow 2 /\ 0 < b pow 2 + t pow 2`
    by metis_tac[sq_add_pos, REAL_ADD_SYM] >>
  `b <> 0 /\ t pow 2 + b pow 2 <> 0 /\ b pow 2 + t pow 2 <> 0` by nz_tac >>
  `inv (1 + (t / b) pow 2) = b pow 2 / (b pow 2 + t pow 2)`
    by (qpat_x_assum `b <> 0` mp_tac >>
        qpat_x_assum `b pow 2 + t pow 2 <> 0` mp_tac >>
        rpt (pop_assum kall_tac) >> RealField.REAL_FIELD_TAC) >>
  diffl_conv_tac >> conj_tac >- nz_tac >>
  asm_rewrite_tac[] >> CONV_TAC reduceLib.REDUCE_CONV >>
  qpat_x_assum `b <> 0` mp_tac >> qpat_x_assum `b pow 2 + t pow 2 <> 0` mp_tac >>
  qpat_x_assum `t pow 2 + b pow 2 <> 0` mp_tac >>
  rpt (pop_assum kall_tac) >> RealField.REAL_FIELD_TAC
QED

Theorem quart_frac_lim[local]:
  !b : real. 0 < b ==>
    ((\t. -t / (6 * (t pow 2 + b pow 2) pow 3) +
          t / (24 * b pow 2 * (t pow 2 + b pow 2) pow 2) +
          t / (16 * b pow 4 * (t pow 2 + b pow 2))) --> 0) at_posinfinity /\
    ((\t. -t / (6 * (t pow 2 + b pow 2) pow 3) +
          t / (24 * b pow 2 * (t pow 2 + b pow 2) pow 2) +
          t / (16 * b pow 4 * (t pow 2 + b pow 2))) --> 0) at_neginfinity
Proof
  rpt gen_tac >> strip_tac >> MATCH_MP_TAC lim_inf_inv >>
  `b <> 0` by (qpat_x_assum `0 < b` mp_tac >> REAL_ARITH_TAC) >>
  qexists_tac `\u. -u pow 5 / (6 * (1 + b pow 2 * u pow 2) pow 3) +
                   u pow 3 / (24 * b pow 2 * (1 + b pow 2 * u pow 2) pow 2) +
                   u / (16 * b pow 4 * (1 + b pow 2 * u pow 2))` >>
  BETA_TAC >> rpt conj_tac
  >- (contl_conv_tac >> simp[])
  >- simp[] >>
  rpt strip_tac >>
  `0 < b pow 2 + t pow 2` by metis_tac[sq_add_pos] >>
  `t pow 2 + b pow 2 <> 0` by (pop_assum mp_tac >> REAL_ARITH_TAC) >>
  `1 + b pow 2 * inv t pow 2 = (t pow 2 + b pow 2) / t pow 2`
    by (qpat_x_assum `t <> 0` mp_tac >> rpt (pop_assum kall_tac) >>
        RealField.REAL_FIELD_TAC) >>
  pop_assum SUBST1_TAC >>
  qpat_x_assum `t <> 0` mp_tac >> qpat_x_assum `_ + _ <> 0` mp_tac >>
  qpat_x_assum `b <> 0` mp_tac >>
  rpt (pop_assum kall_tac) >> RealField.REAL_FIELD_TAC
QED

Theorem quart_anti_lim[local]:
  !b : real. 0 < b ==>
    ((\t. -t / (6 * (t pow 2 + b pow 2) pow 3) +
          t / (24 * b pow 2 * (t pow 2 + b pow 2) pow 2) +
          t / (16 * b pow 4 * (t pow 2 + b pow 2)) +
          inv (16 * b pow 5) * atn (t / b)) -->
       (0 + inv (16 * b pow 5) * (pi / 2))) at_posinfinity /\
    ((\t. -t / (6 * (t pow 2 + b pow 2) pow 3) +
          t / (24 * b pow 2 * (t pow 2 + b pow 2) pow 2) +
          t / (16 * b pow 4 * (t pow 2 + b pow 2)) +
          inv (16 * b pow 5) * atn (t / b)) -->
       (0 + inv (16 * b pow 5) * -(pi / 2))) at_neginfinity
Proof
  rpt gen_tac >> strip_tac >>
  qspec_then `b` mp_tac atn_div_lim >> qspec_then `b` mp_tac quart_frac_lim >>
  asm_rewrite_tac[] >> rpt strip_tac >> HO_MATCH_MP_TAC LIM_ADD >>
  asm_rewrite_tac[] >> HO_MATCH_MP_TAC LIM_CMUL >> asm_rewrite_tac[]
QED

(* The integral of the square of the x-derivative of the Poisson kernel      *)
(* centred at x0, without 4 / pi^2.                                          *)
Theorem integral_quart_poisson_translate:
  !b x0. 0 < b ==>
    lintegrable (\x. (x - x0) pow 2 / (b pow 2 + (x - x0) pow 2) pow 4) /\
    lint (\x. (x - x0) pow 2 / (b pow 2 + (x - x0) pow 2) pow 4) =
    pi / (16 * b pow 5)
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`\t. t pow 2 / (b pow 2 + t pow 2) pow 4`,
               `\t. -t / (6 * (t pow 2 + b pow 2) pow 3) +
                    t / (24 * b pow 2 * (t pow 2 + b pow 2) pow 2) +
                    t / (16 * b pow 4 * (t pow 2 + b pow 2)) +
                    inv (16 * b pow 5) * atn (t / b)`,
               `0 + inv (16 * b pow 5) * (pi / 2)`,
               `0 + inv (16 * b pow 5) * -(pi / 2)`, `x0`]
    mp_tac lint_antideriv_pos_translate >>
  impl_tac
  >- (rpt conj_tac
      >- (gen_tac >> MATCH_MP_TAC quart_antideriv >> first_assum ACCEPT_TAC)
      >- (gen_tac >> BETA_TAC >> MATCH_MP_TAC REAL_LE_DIV >>
          conj_tac >- rewrite_tac[REAL_LE_POW2] >>
          MATCH_MP_TAC REAL_POW_LE >> MATCH_MP_TAC REAL_LE_ADD >>
          rewrite_tac[REAL_LE_POW2])
      >- (gen_tac >> contl_conv_tac >>
          MATCH_MP_TAC REAL_POS_NZ >> MATCH_MP_TAC REAL_POW_LT >>
          metis_tac[sq_add_pos]) >>
      metis_tac[quart_anti_lim]) >>
  BETA_TAC >> strip_tac >> asm_rewrite_tac[] >>
  `b <> 0` by (qpat_x_assum `0 < b` mp_tac >> REAL_ARITH_TAC) >>
  pop_assum mp_tac >> rpt (pop_assum kall_tac) >> RealField.REAL_FIELD_TAC
QED

(* ------------------------------------------------------------------------- *)
(* int e / (pi (e^2 + (x - y)^2)) dy = 1                                     *)
(* ------------------------------------------------------------------------- *)

(* lint_antideriv_pos for rint.                                              *)
Theorem rint_antideriv_pos:
  !g G Lp Lm. (!t. (G diffl g t) t) /\ (!t. 0 <= g t) /\ (!t. g contl t) /\
              (G --> Lp) at_posinfinity /\ (G --> Lm) at_neginfinity ==>
              rintegrable g /\ rint g = Lp - Lm
Proof
  rpt gen_tac >> strip_tac >> MATCH_MP_TAC rint_has_integral_pos >>
  rpt conj_tac
  >- (MATCH_MP_TAC contl_borel >> asm_rewrite_tac[])
  >- asm_rewrite_tac[] >>
  MATCH_MP_TAC has_integral_univ >> qexists_tac `G` >> asm_rewrite_tac[]
QED

(* For Borel f, Mathlib's Integrable and Bochner integral are rintegrable    *)
(* and rint.                                                                 *)
Theorem lintegrable_rintegrable:
  !f. f IN borel_measurable borel /\ lintegrable f ==>
      rintegrable f /\ rint f = lint f
Proof
  rpt gen_tac >> strip_tac >>
  `rintegrable f` suffices_by metis_tac[lint_rint] >>
  qpat_x_assum `lintegrable f` mp_tac >> rewrite_tac[lintegrable_def] >>
  disch_then (qx_choose_then `g` strip_assume_tac) >>
  `g IN borel_measurable borel` by metis_tac[rintegrable_measurable] >>
  `measure_space lborel` by rewrite_tac[measure_space_lborel] >>
  qpat_x_assum `rintegrable g` mp_tac >> rewrite_tac[rintegrable_def] >>
  qspecl_then [`lborel`, `Normal o f`, `Normal o g`] mp_tac
    martingaleTheory.integrable_cong_AE_alt >>
  impl_tac
  >- (asm_rewrite_tac[measurable_space_lborel] >> rpt conj_tac
      >- (HO_MATCH_MP_TAC AE_subset >> qexists_tac `\x. f x = g x` >>
          BETA_TAC >> asm_rewrite_tac[combinTheory.o_THM] >> rpt strip_tac >>
          asm_rewrite_tac[]) >>
      MATCH_MP_TAC normal_measurable >> asm_rewrite_tac[sigma_algebra_borel]) >>
  disch_then SUBST1_TAC >> rewrite_tac[]
QED

Theorem poisson_kernel_antideriv[local]:
  !e x t : real. 0 < e ==>
    ((\y. -(inv pi) * atn ((x - y) / e)) diffl
       (\y. e / (pi * (e pow 2 + (x - y) pow 2))) t) t
Proof
  rpt strip_tac >> BETA_TAC >>
  `0 < e pow 2 + (x - t) pow 2` by metis_tac[sq_add_pos] >>
  `e <> 0 /\ pi <> 0 /\ e pow 2 + (x - t) pow 2 <> 0`
    by (rpt conj_tac >> MATCH_MP_TAC REAL_POS_NZ >> asm_rewrite_tac[PI_POS]) >>
  `inv (1 + ((x - t) / e) pow 2) = e pow 2 / (e pow 2 + (x - t) pow 2)`
    by (qpat_x_assum `e <> 0` mp_tac >>
        qpat_x_assum `e pow 2 + _ <> 0` mp_tac >>
        rpt (pop_assum kall_tac) >> RealField.REAL_FIELD_TAC) >>
  diffl_conv_tac >> conj_tac >- asm_rewrite_tac[] >>
  asm_rewrite_tac[] >> CONV_TAC reduceLib.REDUCE_CONV >>
  qpat_x_assum `e <> 0` mp_tac >> qpat_x_assum `pi <> 0` mp_tac >>
  qpat_x_assum `e pow 2 + _ <> 0` mp_tac >>
  rpt (pop_assum kall_tac) >> RealField.REAL_FIELD_TAC
QED

Theorem poisson_kernel_anti_lim[local]:
  !e x : real. 0 < e ==>
    ((\y. -(inv pi) * atn ((x - y) / e)) --> (-(inv pi) * -(pi / 2)))
      at_posinfinity /\
    ((\y. -(inv pi) * atn ((x - y) / e)) --> (-(inv pi) * (pi / 2)))
      at_neginfinity
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`x`, `e`] mp_tac atn_sub_div_lim >> asm_rewrite_tac[] >>
  strip_tac >> conj_tac >> HO_MATCH_MP_TAC LIM_CMUL >> asm_rewrite_tac[]
QED

(* The Poisson kernel P_e (x - y) has integral 1 in y (and in x).            *)
Theorem integral_poisson_kernel:
  !e x. 0 < e ==>
    rintegrable (\y. e / (pi * (e pow 2 + (x - y) pow 2))) /\
    rint (\y. e / (pi * (e pow 2 + (x - y) pow 2))) = 1 /\
    rintegrable (\y. e / (pi * (e pow 2 + (y - x) pow 2))) /\
    rint (\y. e / (pi * (e pow 2 + (y - x) pow 2))) = 1
Proof
  rpt gen_tac >> strip_tac >>
  `(\y. e / (pi * (e pow 2 + (y - x) pow 2))) =
   (\y. e / (pi * (e pow 2 + (x - y) pow 2)))`
    by (CONV_TAC FUN_EQ_CONV >> qx_gen_tac `y` >> BETA_TAC >>
        `(y - x) pow 2 = (x - y) pow 2` by REAL_ARITH_TAC >> asm_rewrite_tac[]) >>
  pop_assum SUBST1_TAC >>
  qspecl_then [`\y. e / (pi * (e pow 2 + (x - y) pow 2))`,
               `\y. -(inv pi) * atn ((x - y) / e)`,
               `-(inv pi) * -(pi / 2)`, `-(inv pi) * (pi / 2)`]
    mp_tac rint_antideriv_pos >>
  impl_tac
  >- (rpt conj_tac
      >- (gen_tac >> MATCH_MP_TAC poisson_kernel_antideriv >>
          first_assum ACCEPT_TAC)
      >- (gen_tac >> BETA_TAC >> MATCH_MP_TAC REAL_LE_DIV >> conj_tac
          >- (qpat_x_assum `0 < e` mp_tac >> REAL_ARITH_TAC) >>
          MATCH_MP_TAC REAL_LE_MUL >> conj_tac
          >- (mp_tac PI_POS >> REAL_ARITH_TAC) >>
          MATCH_MP_TAC REAL_LE_ADD >> rewrite_tac[REAL_LE_POW2])
      >- (gen_tac >> contl_conv_tac >> MATCH_MP_TAC REAL_POS_NZ >>
          MATCH_MP_TAC REAL_LT_MUL >> rewrite_tac[PI_POS] >>
          metis_tac[sq_add_pos]) >>
      metis_tac[poisson_kernel_anti_lim]) >>
  `-(inv pi) * -(pi / 2) - -(inv pi) * (pi / 2) = 1`
    by (`pi <> 0` by (mp_tac PI_POS >> REAL_ARITH_TAC) >>
        pop_assum mp_tac >> rpt (pop_assum kall_tac) >>
        RealField.REAL_FIELD_TAC) >>
  pop_assum (fn th => rewrite_tac[th]) >> strip_tac >> asm_rewrite_tac[]
QED

(* ------------------------------------------------------------------------- *)
(* GeneralizedCLM: int u^2 and the principal-value formula for u_x           *)
(* ------------------------------------------------------------------------- *)

Theorem velocity_sq_eq[local]:
  !k h x : real. 0 < h ==>
    (k * x / (h * (x pow 2 + h pow 2))) pow 2 =
    (k / h) pow 2 * (x / (h pow 2 + x pow 2)) pow 2
Proof
  rpt strip_tac >>
  `h <> 0` by (qpat_x_assum `0 < h` mp_tac >> REAL_ARITH_TAC) >>
  `0 < h pow 2 + x pow 2` by metis_tac[sq_add_pos] >>
  `h pow 2 + x pow 2 <> 0 /\ x pow 2 + h pow 2 <> 0`
    by (pop_assum mp_tac >> REAL_ARITH_TAC) >>
  ntac 2 (pop_assum mp_tac) >> qpat_x_assum `h <> 0` mp_tac >>
  rpt (pop_assum kall_tac) >> RealField.REAL_FIELD_TAC
QED

(* GeneralizedCLM.integral_sq_velocity: int u^2 = pi K^2 / (2 b^3).          *)
Theorem gclm_integral_sq_velocity:
  !k b0 t. 0 < gclm_height k b0 t ==>
    lintegrable (\x. gclm_velocity k b0 x t pow 2) /\
    lint (\x. gclm_velocity k b0 x t pow 2) =
    pi * k pow 2 / (2 * gclm_height k b0 t pow 3)
Proof
  rpt gen_tac >> strip_tac >> rewrite_tac[gclm_velocity_def] >>
  qabbrev_tac `h = gclm_height k b0 t` >>
  `(\x. (k * x / (h * (x pow 2 + h pow 2))) pow 2) =
   (\x. (k / h) pow 2 * (\x. (x / (h pow 2 + x pow 2)) pow 2) x)`
    by (CONV_TAC FUN_EQ_CONV >> gen_tac >> BETA_TAC >>
        MATCH_MP_TAC velocity_sq_eq >> first_assum ACCEPT_TAC) >>
  pop_assum SUBST1_TAC >>
  qspec_then `h` mp_tac integral_sq_conjugate_poisson_lintegrable >>
  asm_rewrite_tac[] >> strip_tac >>
  drule_then (qspec_then `(k / h) pow 2` mp_tac) lint_cmul >> strip_tac >>
  asm_rewrite_tac[] >>
  `h <> 0` by (qpat_x_assum `0 < h` mp_tac >> REAL_ARITH_TAC) >>
  pop_assum mp_tac >> rpt (pop_assum kall_tac) >> RealField.REAL_FIELD_TAC
QED

(* GeneralizedCLM.hasHilbertPV: u_x is the principal value of w.             *)
Theorem gclm_has_hilbert_pv:
  !k b0 t. 0 < gclm_height k b0 t ==>
    !x. has_hilbert_pv (\y. gclm_vorticity k b0 y t) x
          (lderiv (\y. gclm_velocity k b0 y t) x)
Proof
  rpt strip_tac >>
  drule_then (qspec_then `x` assume_tac) gclm_velocity_diffl >>
  imp_res_tac lderiv_eq >> asm_rewrite_tac[] >>
  drule gclm_vorticity_eq_deriv_poisson >> disch_then SUBST1_TAC >>
  qspec_then `gclm_height k b0 t` mp_tac has_hilbert_pv_deriv_poisson >>
  asm_rewrite_tac[] >> disch_then (qspec_then `x` mp_tac) >>
  disch_then (mp_tac o MATCH_MP has_hilbert_pv_const_mul) >>
  disch_then (qspec_then `k / gclm_height k b0 t` mp_tac) >>
  BETA_TAC >> disch_then ACCEPT_TAC
QED

(* GeneralizedCLM.hasHilbertPV_translate: the same for the solution          *)
(* translated by x0, on the existence interval.                              *)
Theorem gclm_has_hilbert_pv_translate:
  !k b0 t. 0 < k ==> !x0. t < 8 * b0 pow 3 / (3 * k) ==>
    !x. has_hilbert_pv
          (\y. (fields_translate (gclm_fields k b0) x0).vorticity y t) x
          (lderiv (\y. (fields_translate (gclm_fields k b0) x0).velocity y t) x)
Proof
  rpt strip_tac >> MATCH_MP_TAC fields_has_hilbert_pv_translate >>
  rewrite_tac[gclm_fields_vorticity, gclm_fields_velocity] >>
  `0 < gclm_height k b0 t` by metis_tac[gclm_cube_pos, gclm_height_pos] >>
  drule gclm_has_hilbert_pv >> disch_then (qspec_then `x - x0` ACCEPT_TAC)
QED

(* The integral clauses of GeneralizedCLM.blowup: u (., t) of the solution   *)
(* translated by x0 is square integrable and int u^2 = 4 pi K / 3 w (t).     *)
Theorem gclm_translate_integral_sq_velocity:
  !k b0 x0 t : real. 0 < k /\ t < 8 * b0 pow 3 / (3 * k) ==>
    lintegrable
      (\x. (fields_translate (gclm_fields k b0) x0).velocity x t pow 2) /\
    lint (\x. (fields_translate (gclm_fields k b0) x0).velocity x t pow 2) =
    4 * pi * k / 3 * ode_solution 2 (3 * k / (8 * b0 pow 3)) t
Proof
  rpt gen_tac >> strip_tac >>
  `0 < b0 pow 3 - 3 * k * t / 8` by metis_tac[gclm_cube_pos] >>
  `0 < gclm_height k b0 t` by metis_tac[gclm_height_pos] >>
  `ode_solution 2 (3 * k / (8 * b0 pow 3)) t =
   3 * k / (8 * gclm_height k b0 t pow 3)`
    by (MATCH_MP_TAC gclm_solution_two_eq >> asm_rewrite_tac[]) >>
  pop_assum SUBST1_TAC >>
  rewrite_tac[fields_translate_velocity, gclm_fields_velocity,
              gclm_velocity_def] >>
  qabbrev_tac `h = gclm_height k b0 t` >>
  `(\x. (k * (x - x0) / (h * ((x - x0) pow 2 + h pow 2))) pow 2) =
   (\x. (k / h) pow 2 * (\x. ((x - x0) / (h pow 2 + (x - x0) pow 2)) pow 2) x)`
    by (CONV_TAC FUN_EQ_CONV >> gen_tac >> BETA_TAC >>
        MATCH_MP_TAC velocity_sq_eq >> first_assum ACCEPT_TAC) >>
  pop_assum SUBST1_TAC >>
  qspecl_then [`h`, `x0`] mp_tac integral_sq_conjugate_poisson_translate >>
  asm_rewrite_tac[] >> strip_tac >>
  drule_then (qspec_then `(k / h) pow 2` mp_tac) lint_cmul >> strip_tac >>
  asm_rewrite_tac[] >>
  `h <> 0` by (qpat_x_assum `0 < h` mp_tac >> REAL_ARITH_TAC) >>
  pop_assum mp_tac >> rpt (pop_assum kall_tac) >> RealField.REAL_FIELD_TAC
QED

val _ = export_theory ();

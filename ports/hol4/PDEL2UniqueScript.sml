(* ========================================================================= *)
(* Uniqueness of L^2 limits: two L^2 limits (l2_tendsto) of one sequence of  *)
(* Borel functions agree almost everywhere. From |g - h|^2 <= 2 |f_n - g|^2  *)
(* + 2 |f_n - h|^2 the integral of |g - h|^2 is at most every e > 0, so it   *)
(* is 0, and |g - h|^2 = 0 almost everywhere.                                *)
(* ========================================================================= *)

open HolKernel Parse boolLib bossLib;
open realTheory realLib transcTheory complexTheory seqTheory pred_setTheory
     extrealTheory measureTheory borelTheory real_borelTheory lebesgueTheory
     martingaleTheory lebesgue_measureTheory sigma_algebraTheory combinTheory
     PDEFourierL2Theory PDEComplexIntTheory;

val _ = new_theory "PDEL2Unique";

Theorem modu_sub_sq_le:
  !a g h : complex.
    modu (g - h) pow 2 <= 2 * modu (a - g) pow 2 + 2 * modu (a - h) pow 2
Proof
  rpt gen_tac >> rewrite_tac[MODU_POW2, RE_SUB, IM_SUB] >>
  qspec_then `(RE a - RE g) + (RE a - RE h)` mp_tac REAL_LE_POW2 >>
  qspec_then `(IM a - IM g) + (IM a - IM h)` mp_tac REAL_LE_POW2 >>
  REAL_ARITH_TAC
QED

Theorem modu_sub_sq_borel:
  !u v. cborel u /\ cborel v ==>
        (\x. Normal (modu (u x - v x) pow 2)) IN
        Borel_measurable (measurable_space lborel)
Proof
  rpt strip_tac >>
  `cmeasurable borel (\x. u x - v x)`
    by (MATCH_MP_TAC cmeasurable_sub >>
        fs[GSYM cborel_cmeasurable, sigma_algebra_borel]) >>
  `(\x. modu (u x - v x)) IN borel_measurable borel`
    by (qspecl_then [`borel`, `\x. u x - v x`] mp_tac cmeasurable_modu >>
        simp[sigma_algebra_borel]) >>
  `(\x. modu (u x - v x) pow 2) IN borel_measurable borel`
    by (rewrite_tac[POW_2] >>
        qspecl_then [`borel`, `\x. modu (u x - v x)`, `\x. modu (u x - v x)`]
          mp_tac in_borel_measurable_mul2 >>
        simp[sigma_algebra_borel]) >>
  rewrite_tac[measurable_space_lborel] >>
  qspecl_then [`borel`, `\x. modu (u x - v x) pow 2`] mp_tac normal_measurable >>
  simp[sigma_algebra_borel, o_DEF]
QED

Theorem ext_quarter_bound[local]:
  !a b e. 0 <= a /\ a < Normal (e / 4) /\ 0 <= b /\ b < Normal (e / 4) ==>
          Normal 2 * (a + b) <= Normal e
Proof
  Cases >> Cases >>
  simp[extreal_of_num_def, extreal_le_eq, extreal_lt_eq, extreal_add_def,
       extreal_mul_def, le_infty, lt_infty] >>
  rpt strip_tac >> rpt (pop_assum mp_tac) >> REAL_ARITH_TAC
QED

Theorem l2_dist_bound:
  !fs g h e. (!n. cborel (fs n)) /\ cborel g /\ cborel h /\
             l2_tendsto fs g /\ l2_tendsto fs h /\ 0 < e ==>
             pos_fn_integral lborel (\x. Normal (modu (g x - h x) pow 2)) <=
             Normal e
Proof
  rpt strip_tac >>
  qpat_x_assum `l2_tendsto fs g` (mp_tac o REWRITE_RULE[l2_tendsto_def]) >>
  disch_then (qspec_then `e / 4` mp_tac) >>
  impl_tac >- (qpat_x_assum `0 < e` mp_tac >> REAL_ARITH_TAC) >>
  disch_then (qx_choose_then `N1` assume_tac) >>
  qpat_x_assum `l2_tendsto fs h` (mp_tac o REWRITE_RULE[l2_tendsto_def]) >>
  disch_then (qspec_then `e / 4` mp_tac) >>
  impl_tac >- (qpat_x_assum `0 < e` mp_tac >> REAL_ARITH_TAC) >>
  disch_then (qx_choose_then `N2` assume_tac) >>
  `pos_fn_integral lborel (\x. Normal (modu (fs (N1 + N2) x - g x) pow 2)) <
   Normal (e / 4)`
    by (qpat_x_assum `!n. N1 <= n ==> _` MATCH_MP_TAC >> simp[]) >>
  `pos_fn_integral lborel (\x. Normal (modu (fs (N1 + N2) x - h x) pow 2)) <
   Normal (e / 4)`
    by (qpat_x_assum `!n. N2 <= n ==> _` MATCH_MP_TAC >> simp[]) >>
  `pos_fn_integral lborel (\x. Normal (modu (g x - h x) pow 2)) <=
   pos_fn_integral lborel (\x. Normal 2 *
     (Normal (modu (fs (N1 + N2) x - g x) pow 2) +
      Normal (modu (fs (N1 + N2) x - h x) pow 2)))`
    by (MATCH_MP_TAC pos_fn_integral_mono >> rpt strip_tac >> BETA_TAC >>
        REWRITE_TAC[extreal_add_def, extreal_mul_def, extreal_le_eq,
                    extreal_of_num_def, REAL_LE_POW2] >>
        qspecl_then [`fs (N1 + N2) x`, `g x`, `h x`] mp_tac modu_sub_sq_le >>
        REAL_ARITH_TAC) >>
  `pos_fn_integral lborel (\x. Normal 2 *
     (Normal (modu (fs (N1 + N2) x - g x) pow 2) +
      Normal (modu (fs (N1 + N2) x - h x) pow 2))) =
   Normal 2 *
   (pos_fn_integral lborel (\x. Normal (modu (fs (N1 + N2) x - g x) pow 2)) +
    pos_fn_integral lborel (\x. Normal (modu (fs (N1 + N2) x - h x) pow 2)))`
    by (qspecl_then [`lborel`,
          `\x. Normal (modu (fs (N1 + N2) x - g x) pow 2) +
               Normal (modu (fs (N1 + N2) x - h x) pow 2)`, `2`]
          mp_tac pos_fn_integral_cmul >>
        BETA_TAC >>
        impl_tac >-
          (rw[measure_space_lborel, extreal_add_def, extreal_of_num_def,
              extreal_le_eq] >>
           MATCH_MP_TAC REAL_LE_ADD >> REWRITE_TAC[REAL_LE_POW2]) >>
        disch_then SUBST1_TAC >> AP_TERM_TAC >>
        qspecl_then [`lborel`,
          `\x. Normal (modu (fs (N1 + N2) x - g x) pow 2)`,
          `\x. Normal (modu (fs (N1 + N2) x - h x) pow 2)`]
          mp_tac pos_fn_integral_add >>
        BETA_TAC >> disch_then MATCH_MP_TAC >>
        rpt conj_tac >>
        TRY (MATCH_MP_TAC modu_sub_sq_borel >> ASM_REWRITE_TAC[]) >>
        rw[measure_space_lborel, extreal_of_num_def, extreal_le_eq,
           REAL_LE_POW2]) >>
  MATCH_MP_TAC le_trans >>
  qexists_tac `pos_fn_integral lborel (\x. Normal 2 *
     (Normal (modu (fs (N1 + N2) x - g x) pow 2) +
      Normal (modu (fs (N1 + N2) x - h x) pow 2)))` >>
  conj_tac >- ASM_REWRITE_TAC[] >>
  ASM_REWRITE_TAC[] >>
  MATCH_MP_TAC ext_quarter_bound >> ASM_REWRITE_TAC[] >>
  conj_tac >> MATCH_MP_TAC pos_fn_integral_pos >>
  rw[measure_space_lborel, extreal_of_num_def, extreal_le_eq, REAL_LE_POW2]
QED

(* Two L^2 limits of the same sequence agree almost everywhere.              *)
Theorem l2_tendsto_unique:
  !fs g h. (!n. cborel (fs n)) /\ cborel g /\ cborel h /\
           l2_tendsto fs g /\ l2_tendsto fs h ==> AE x::lborel. g x = h x
Proof
  rpt strip_tac >>
  `!e. 0 < e ==>
       pos_fn_integral lborel (\x. Normal (modu (g x - h x) pow 2)) <= Normal e`
    by (rpt strip_tac >> MATCH_MP_TAC l2_dist_bound >> qexists_tac `fs` >>
        ASM_REWRITE_TAC[]) >>
  `pos_fn_integral lborel (\x. Normal (modu (g x - h x) pow 2)) <= 0`
    by (MATCH_MP_TAC le_epsilon >> Cases >>
        simp[extreal_of_num_def, lt_infty, extreal_lt_eq, extreal_add_def,
             REAL_ADD_LID]) >>
  `pos_fn_integral lborel (\x. Normal (modu (g x - h x) pow 2)) = 0`
    by (REWRITE_TAC[GSYM le_antisym] >> ASM_REWRITE_TAC[] >>
        MATCH_MP_TAC pos_fn_integral_pos >>
        rw[measure_space_lborel, extreal_of_num_def, extreal_le_eq,
           REAL_LE_POW2]) >>
  `AE x::lborel. Normal (modu (g x - h x) pow 2) = 0`
    by (HO_MATCH_MP_TAC pos_fn_integral_eq_0_imp_AE_0 >>
        ASM_REWRITE_TAC[measure_space_lborel] >>
        conj_tac >- (MATCH_MP_TAC modu_sub_sq_borel >> ASM_REWRITE_TAC[]) >>
        rw[extreal_of_num_def, extreal_le_eq, REAL_LE_POW2]) >>
  HO_MATCH_MP_TAC AE_subset >>
  qexists_tac `\x. Normal (modu (g x - h x) pow 2) = 0` >>
  BETA_TAC >> ASM_REWRITE_TAC[] >>
  rpt strip_tac >>
  fs[extreal_of_num_def, POW_ZERO_EQ, GSYM MODU_ZERO, COMPLEX_SUB_0]
QED

(* The choices in fourier_L2 and fourier_inv_L2 are L^2 limits of the        *)
(* transforms of the truncations, and agree a.e. with any such limit.        *)
Theorem fourier_L2_ae:
  !f g. (!n. cborel (fourier (trunc n f))) /\ cL2 g /\
        l2_tendsto (\n. fourier (trunc n f)) g ==>
        cL2 (fourier_L2 f) /\
        l2_tendsto (\n. fourier (trunc n f)) (fourier_L2 f) /\
        AE x::lborel. fourier_L2 f x = g x
Proof
  rpt gen_tac >> strip_tac >>
  `cL2 (fourier_L2 f) /\ l2_tendsto (\n. fourier (trunc n f)) (fourier_L2 f)`
    by (rewrite_tac[fourier_L2_def] >>
        qspecl_then [`\g. cL2 g /\ l2_tendsto (\n. fourier (trunc n f)) g`, `g`]
          mp_tac SELECT_AX >>
        BETA_TAC >> disch_then MATCH_MP_TAC >> ASM_REWRITE_TAC[]) >>
  ASM_REWRITE_TAC[] >>
  MATCH_MP_TAC l2_tendsto_unique >>
  qexists_tac `\n. fourier (trunc n f)` >>
  fs[cL2_def]
QED

Theorem fourier_inv_L2_ae:
  !g f. (!n. cborel (fourier_inv (trunc n g))) /\ cL2 f /\
        l2_tendsto (\n. fourier_inv (trunc n g)) f ==>
        cL2 (fourier_inv_L2 g) /\
        l2_tendsto (\n. fourier_inv (trunc n g)) (fourier_inv_L2 g) /\
        AE x::lborel. fourier_inv_L2 g x = f x
Proof
  rpt gen_tac >> strip_tac >>
  `cL2 (fourier_inv_L2 g) /\
   l2_tendsto (\n. fourier_inv (trunc n g)) (fourier_inv_L2 g)`
    by (rewrite_tac[fourier_inv_L2_def] >>
        qspecl_then [`\f. cL2 f /\ l2_tendsto (\n. fourier_inv (trunc n g)) f`,
                     `f`] mp_tac SELECT_AX >>
        BETA_TAC >> disch_then MATCH_MP_TAC >> ASM_REWRITE_TAC[]) >>
  ASM_REWRITE_TAC[] >>
  MATCH_MP_TAC l2_tendsto_unique >>
  qexists_tac `\n. fourier_inv (trunc n g)` >>
  fs[cL2_def]
QED

(* Truncations converge in L^2: |trunc n f - f|^2 = |f|^2 1_{|x| > n} tends  *)
(* to 0 pointwise under the integrable bound |f|^2 (dominated convergence).  *)
Theorem trunc_sub_sq:
  !n (f : real -> complex) x.
    modu (trunc n f x - f x) pow 2 =
    if abs x <= &n then 0 else modu (f x) pow 2
Proof
  rpt gen_tac >> rewrite_tac[trunc_def] >> COND_CASES_TAC >>
  rewrite_tac[COMPLEX_SUB_REFL, MODU_0, COMPLEX_SUB_LZERO, MODU_NEG, POW_2,
              REAL_MUL_LZERO]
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

Theorem trunc_sq_borel:
  !(f : real -> complex) n.
    (\x. modu (f x) pow 2) IN borel_measurable borel ==>
    (\x. if abs x <= &n then 0 else modu (f x) pow 2) IN
    borel_measurable borel
Proof
  rpt strip_tac >>
  `(\x. (\x. modu (f x) pow 2) x * indicator {t | &n < abs t} x) IN
   borel_measurable borel`
    by (MATCH_MP_TAC in_borel_measurable_mul_indicator >>
        asm_rewrite_tac[sigma_algebra_borel, borel_abs_gt]) >>
  `(\x. if abs x <= &n then 0 else modu (f x) pow 2) =
   (\x. (\x. modu (f x) pow 2) x * indicator {t | &n < abs t} x)`
    by (rewrite_tac[FUN_EQ_THM, real_sigmaTheory.indicator] >> BETA_TAC >>
        CONV_TAC (DEPTH_CONV pred_setLib.SET_SPEC_CONV) >> gen_tac >>
        Cases_on `abs x <= &n` >> ASM_REWRITE_TAC[] >| [
          `~(&n < abs x)` by (pop_assum mp_tac >> REAL_ARITH_TAC) >>
          ASM_REWRITE_TAC[REAL_MUL_RZERO],
          `&n < abs x` by (pop_assum mp_tac >> REAL_ARITH_TAC) >>
          ASM_REWRITE_TAC[REAL_MUL_RID]]) >>
  pop_assum SUBST1_TAC >> asm_rewrite_tac[]
QED

Theorem l2_tendsto_trunc:
  !f. cL2 f ==> l2_tendsto (\n. trunc n f) f
Proof
  rpt strip_tac >>
  `rintegrable (\x. modu (f x) pow 2)` by fs[cL2_def, rintegrable_def] >>
  `(\x. modu (f x) pow 2) IN borel_measurable borel`
    by (MATCH_MP_TAC rintegrable_measurable >> ASM_REWRITE_TAC[]) >>
  `!n. rintegrable (\x. if abs x <= &n then 0 else modu (f x) pow 2)`
    by (gen_tac >> MATCH_MP_TAC rintegrable_bound >>
        qexists_tac `\x. modu (f x) pow 2` >>
        rpt conj_tac >- (MATCH_MP_TAC trunc_sq_borel >> ASM_REWRITE_TAC[])
        >- ASM_REWRITE_TAC[] >>
        BETA_TAC >> gen_tac >>
        COND_CASES_TAC >> rewrite_tac[ABS_0, REAL_LE_POW2] >>
        `abs (modu (f x) pow 2) = modu (f x) pow 2`
          by rewrite_tac[ABS_REFL, REAL_LE_POW2] >>
        ASM_REWRITE_TAC[REAL_LE_REFL]) >>
  qspecl_then [`\x. 0`, `\x. modu (f x) pow 2`,
               `\n x. if abs x <= &n then 0 else modu (f x) pow 2`]
    mp_tac PDEFubiniTheory.rint_dominated >>
  BETA_TAC >> ASM_REWRITE_TAC[] >>
  impl_tac >- (
    conj_tac >- (
      rpt gen_tac >> COND_CASES_TAC >> rewrite_tac[ABS_0, REAL_LE_POW2] >>
      `abs (modu (f x) pow 2) = modu (f x) pow 2`
        by rewrite_tac[ABS_REFL, REAL_LE_POW2] >>
      ASM_REWRITE_TAC[REAL_LE_REFL]) >>
    gen_tac >>
    rewrite_tac[real_topologyTheory.LIM_SEQUENTIALLY, metricTheory.dist] >>
    BETA_TAC >> rpt strip_tac >>
    qspec_then `abs x` strip_assume_tac SIMP_REAL_ARCH >>
    qexists_tac `n` >> rpt strip_tac >>
    `abs x <= &n'`
      by (`&n <= (&n' : real)` by ASM_REWRITE_TAC[REAL_OF_NUM_LE] >>
          qpat_x_assum `abs x <= &n` mp_tac >>
          qpat_x_assum `&n <= &n'` mp_tac >> REAL_ARITH_TAC) >>
    ASM_REWRITE_TAC[REAL_SUB_REFL, ABS_0]) >>
  rewrite_tac[rint_zero, real_topologyTheory.LIM_SEQUENTIALLY,
              metricTheory.dist] >> BETA_TAC >>
  rewrite_tac[REAL_SUB_RZERO] >> strip_tac >>
  rewrite_tac[l2_tendsto_def] >> BETA_TAC >> rpt strip_tac >>
  first_x_assum (qspec_then `e` mp_tac) >> ASM_REWRITE_TAC[] >>
  disch_then (qx_choose_then `N` assume_tac) >>
  qexists_tac `N` >> rpt strip_tac >>
  rewrite_tac[trunc_sub_sq] >>
  `pos_fn_integral lborel
     (\x. Normal (if abs x <= &n then 0 else modu (f x) pow 2)) =
   Normal (rint (\x. if abs x <= &n then 0 else modu (f x) pow 2))`
    by (qspec_then `\x. if abs x <= &n then 0 else modu (f x) pow 2`
          mp_tac rint_pos_fn >>
        ASM_REWRITE_TAC[o_DEF] >> BETA_TAC >> disch_then MATCH_MP_TAC >>
        gen_tac >> COND_CASES_TAC >> rewrite_tac[REAL_LE_REFL, REAL_LE_POW2]) >>
  ASM_REWRITE_TAC[extreal_lt_eq] >>
  MATCH_MP_TAC REAL_LET_TRANS >>
  qexists_tac `abs (rint (\x. if abs x <= &n then 0 else modu (f x) pow 2))` >>
  rewrite_tac[ABS_LE] >>
  first_x_assum MATCH_MP_TAC >> ASM_REWRITE_TAC[]
QED

val _ = export_theory();

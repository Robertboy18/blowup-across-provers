(* ========================================================================= *)
(* Plancherel on L^1 cap L^2 and the bridge to is_hilbert_pair.              *)
(* (a) truncations of L^2 functions are L^1 and L^2, Fourier transforms of   *)
(*     L^1 functions are Borel and bounded;                                  *)
(* (c) the pairing <F h, G> = <h, F^-1 G> for h, G in L^1 (Fubini);          *)
(* (b) the Plancherel inequality ||F h||_2 <= ||h||_2 on L^1 cap L^2, and    *)
(*     the same for F^-1: the pairing with G = F h exp (-2 pi e |xi|) and    *)
(*     the Fourier transform of the Poisson kernel give the Poisson average  *)
(*     of h, Schur's test bounds it by ||h||^2, then e -> 0.                 *)
(* (d) the bridge pair_of_fourier: F^-1 G = P, F^-1 K = Q, ||G|| <= ||P||    *)
(*     and K = -i sgn G a.e. give is_hilbert_pair P Q (the transforms of     *)
(*     the truncations of P tend to G in L^2, l2_tendsto_fourier_trunc).     *)
(* ========================================================================= *)

open HolKernel Parse boolLib bossLib;
open realTheory realLib transcTheory limTheory complexTheory seqTheory
     pred_setTheory extrealTheory measureTheory borelTheory real_borelTheory
     lebesgueTheory martingaleTheory lebesgue_measureTheory sigma_algebraTheory
     combinTheory PDEFourierL2Theory PDEComplexIntTheory PDEL2UniqueTheory
     PDEFubiniTheory PDEImproperTheory PDEPrincipalValueTheory
     PDEPoissonIntegralsTheory;

val _ = new_theory "PDEPlancherel";

Theorem borel_abs_le:
  !e. {t | abs t <= e} IN subsets borel
Proof
  gen_tac >>
  `{t | abs t <= e} = {t | -e <= t} INTER {t | t <= e}`
    by (rw[EXTENSION] >> REAL_ARITH_TAC) >>
  pop_assum SUBST1_TAC >> MATCH_MP_TAC SIGMA_ALGEBRA_INTER >>
  rewrite_tac[sigma_algebra_borel, borel_measurable_sets_ge,
              borel_measurable_sets_le]
QED

Theorem borel_trunc_real:
  !n g. g IN borel_measurable borel ==>
        (\x. if abs x <= &n then g x else 0) IN borel_measurable borel
Proof
  rpt strip_tac >>
  `(\x. g x * indicator {t | abs t <= &n} x) IN borel_measurable borel`
    by (MATCH_MP_TAC in_borel_measurable_mul_indicator >>
        asm_rewrite_tac[sigma_algebra_borel, borel_abs_le]) >>
  `(\x. if abs x <= &n then g x else 0) =
   (\x. g x * indicator {t | abs t <= &n} x)`
    by (rewrite_tac[FUN_EQ_THM, real_sigmaTheory.indicator] >> BETA_TAC >>
        CONV_TAC (DEPTH_CONV pred_setLib.SET_SPEC_CONV) >> gen_tac >>
        COND_CASES_TAC >> ASM_REWRITE_TAC[REAL_MUL_RZERO, REAL_MUL_RID]) >>
  pop_assum SUBST1_TAC >> asm_rewrite_tac[]
QED

Theorem cborel_trunc:
  !n f. cborel f ==> cborel (trunc n f)
Proof
  rpt strip_tac >> fs[cborel_def, trunc_def] >>
  `(\x. RE (if abs x <= &n then f x else 0)) =
   (\x. if abs x <= &n then RE (f x) else 0) /\
   (\x. IM (if abs x <= &n then f x else 0)) =
   (\x. if abs x <= &n then IM (f x) else 0)`
    by (rewrite_tac[FUN_EQ_THM] >> BETA_TAC >> conj_tac >> gen_tac >>
        COND_CASES_TAC >>
        rewrite_tac[complex_of_num, complex_of_real, RE, IM]) >>
  ASM_REWRITE_TAC[] >> conj_tac >| [
    qspecl_then [`n`, `\x. RE (f x)`] mp_tac borel_trunc_real,
    qspecl_then [`n`, `\x. IM (f x)`] mp_tac borel_trunc_real] >>
  BETA_TAC >> disch_then MATCH_MP_TAC >> ASM_REWRITE_TAC[]
QED

Theorem rintegrable_box:
  !n. rintegrable (\x. if abs x <= &n then 1 else 0)
Proof
  gen_tac >> rewrite_tac[rintegrable_def] >>
  `Normal o (\x:real. if abs x <= &n then 1 else 0) =
   indicator_fn {t:real | abs t <= &n}`
    by (rewrite_tac[FUN_EQ_THM, indicator_fn_def, o_DEF] >> BETA_TAC >>
        CONV_TAC (DEPTH_CONV pred_setLib.SET_SPEC_CONV) >> gen_tac >>
        COND_CASES_TAC >> rewrite_tac[normal_1, normal_0]) >>
  pop_assum SUBST1_TAC >> MATCH_MP_TAC integrable_indicator >>
  rewrite_tac[sets_lborel, borel_abs_le, measure_space_lborel] >>
  `{t:real | abs t <= &n} = interval [(-&n, &n)]`
    by (rw[EXTENSION, real_topologyTheory.IN_INTERVAL] >> REAL_ARITH_TAC) >>
  pop_assum SUBST1_TAC >>
  `-&n <= (&n : real)` by (rewrite_tac[REAL_NEG_LE0, REAL_POS] >>
                           REAL_ARITH_TAC) >>
  `lambda (interval [(-&n, &n)]) = Normal (&n - -&n)`
    by (MATCH_MP_TAC lambda_closed_interval >> ASM_REWRITE_TAC[]) >>
  ASM_REWRITE_TAC[lt_infty]
QED

Theorem cborel_modu_sq:
  !f. cborel f ==> (\x. modu (f x) pow 2) IN borel_measurable borel
Proof
  rpt strip_tac >>
  `(\x. modu (f x)) IN borel_measurable borel`
    by (qspecl_then [`borel`, `f`] mp_tac cmeasurable_modu >>
        fs[sigma_algebra_borel, GSYM cborel_cmeasurable]) >>
  MATCH_MP_TAC in_borel_measurable_pow2 >>
  qexists_tac `\x. modu (f x)` >> BETA_TAC >>
  ASM_REWRITE_TAC[sigma_algebra_borel]
QED

Theorem cintegrable_trunc:
  !n f. cL2 f ==> cintegrable (trunc n f)
Proof
  rpt strip_tac >> MATCH_MP_TAC cintegrable_bound >>
  qexists_tac `\x. (if abs x <= &n then 1 else 0) + modu (f x) pow 2` >>
  rpt conj_tac
  >- (MATCH_MP_TAC cborel_trunc >> fs[cL2_def])
  >- (qspecl_then [`\x. if abs x <= &n then 1 else 0`,
                   `\x. modu (f x) pow 2`] mp_tac rint_add >>
      BETA_TAC >> impl_tac
      >- (conj_tac >- rewrite_tac[rintegrable_box] >>
          fs[cL2_def, rintegrable_def]) >>
      strip_tac >> ASM_REWRITE_TAC[]) >>
  gen_tac >> BETA_TAC >> rewrite_tac[trunc_def] >> COND_CASES_TAC
  >- (qspec_then `modu (f x) - 1` mp_tac REAL_LE_POW2 >>
      qspec_then `f x` mp_tac MODU_POS >> REAL_ARITH_TAC) >>
  rewrite_tac[MODU_0, REAL_ADD_LID, REAL_LE_POW2]
QED

Theorem cL2_trunc:
  !n f. cL2 f ==> cL2 (trunc n f)
Proof
  rpt strip_tac >> rewrite_tac[cL2_def] >> conj_tac
  >- (MATCH_MP_TAC cborel_trunc >> fs[cL2_def]) >>
  rewrite_tac[GSYM rintegrable_def] >>
  MATCH_MP_TAC rintegrable_bound >>
  qexists_tac `\x. modu (f x) pow 2` >> rpt conj_tac
  >- (MATCH_MP_TAC cborel_modu_sq >> MATCH_MP_TAC cborel_trunc >>
      fs[cL2_def])
  >- fs[cL2_def, rintegrable_def] >>
  gen_tac >> BETA_TAC >> rewrite_tac[trunc_def] >> COND_CASES_TAC >>
  rewrite_tac[MODU_0, POW_2, REAL_MUL_LZERO, ABS_0, REAL_LE_SQUARE] >>
  `abs (modu (f x) * modu (f x)) = modu (f x) * modu (f x)`
    by rewrite_tac[ABS_REFL, REAL_LE_SQUARE] >>
  ASM_REWRITE_TAC[REAL_LE_REFL]
QED

Theorem borel2_phase:
  !c. (\p:real#real. c * FST p * SND p) IN borel_measurable (borel CROSS borel)
Proof
  gen_tac >> MATCH_MP_TAC in_borel_measurable_mul >>
  qexistsl_tac [`\p. c * FST p`, `SND`] >>
  rewrite_tac[sigma_algebra_borel2, borel2_SND] >> BETA_TAC >>
  rewrite_tac[] >> MATCH_MP_TAC in_borel_measurable_cmul >>
  qexistsl_tac [`FST`, `c`] >>
  rewrite_tac[sigma_algebra_borel2, borel2_FST] >> BETA_TAC >> rewrite_tac[]
QED

Theorem cintegrable_exp_mul:
  !h t. cintegrable h /\ t IN borel_measurable borel ==>
        cintegrable (\x. exp (i * complex_of_real (t x)) * h x)
Proof
  rpt strip_tac >> MATCH_MP_TAC cintegrable_bound >>
  qexists_tac `\x. modu (h x)` >> rpt conj_tac
  >- (rewrite_tac[cborel_cmeasurable] >>
      qspecl_then [`borel`, `\x. exp (i * complex_of_real (t x))`, `h`]
        mp_tac cmeasurable_mul >> BETA_TAC >> disch_then MATCH_MP_TAC >>
      fs[sigma_algebra_borel, cintegrable_def, GSYM cborel_cmeasurable] >>
      rewrite_tac[cborel_cmeasurable] >> MATCH_MP_TAC cmeasurable_exp_i >>
      ASM_REWRITE_TAC[sigma_algebra_borel])
  >- (MATCH_MP_TAC cintegrable_modu >> ASM_REWRITE_TAC[]) >>
  BETA_TAC >> rewrite_tac[MODU_MUL, modu_exp_i, REAL_MUL_LID, REAL_LE_REFL]
QED

Theorem cintegrable_exp_lin:
  !h c. cintegrable h ==>
        cintegrable (\y. exp (i * complex_of_real (c * y)) * h y)
Proof
  rpt strip_tac >>
  qspecl_then [`h`, `\y. c * y`] mp_tac cintegrable_exp_mul >>
  BETA_TAC >> disch_then MATCH_MP_TAC >> ASM_REWRITE_TAC[] >>
  MATCH_MP_TAC in_borel_measurable_cmul >>
  qexistsl_tac [`\y. y`, `c`] >>
  rewrite_tac[sigma_algebra_borel, in_borel_measurable_I] >> BETA_TAC >>
  rewrite_tac[]
QED

Theorem fourier_alt:
  !h xi. fourier h xi =
         cint (\x. exp (i * complex_of_real (-(2 * pi) * xi * x)) * h x)
Proof
  rpt gen_tac >> rewrite_tac[fourier_def] >> AP_TERM_TAC >>
  rewrite_tac[FUN_EQ_THM] >> gen_tac >> BETA_TAC >>
  `(-(2 * pi * x * xi) : real) = -(2 * pi) * xi * x` by REAL_ARITH_TAC >>
  ASM_REWRITE_TAC[]
QED

Theorem fourier_inv_alt:
  !g x. fourier_inv g x =
        cint (\xi. exp (i * complex_of_real (2 * pi * x * xi)) * g xi)
Proof
  rpt gen_tac >> rewrite_tac[fourier_inv_def] >> AP_TERM_TAC >>
  rewrite_tac[FUN_EQ_THM] >> qx_gen_tac `xi` >> BETA_TAC >>
  `((2 * pi * xi * x) : real) = 2 * pi * x * xi` by REAL_ARITH_TAC >>
  ASM_REWRITE_TAC[]
QED

Theorem modu_cint_exp_le:
  !h c. cintegrable h ==>
        modu (cint (\y. exp (i * complex_of_real (c * y)) * h y)) <=
        rint (\y. modu (h y))
Proof
  rpt strip_tac >>
  qspec_then `\y. exp (i * complex_of_real (c * y)) * h y` mp_tac
    modu_cint_le >>
  BETA_TAC >> rewrite_tac[MODU_MUL, modu_exp_i, REAL_MUL_LID] >>
  disch_then MATCH_MP_TAC >> MATCH_MP_TAC cintegrable_exp_lin >>
  ASM_REWRITE_TAC[]
QED

Theorem modu_fourier_le:
  !h xi. cintegrable h ==> modu (fourier h xi) <= rint (\x. modu (h x))
Proof
  rpt strip_tac >> rewrite_tac[fourier_alt] >>
  MATCH_MP_TAC modu_cint_exp_le >> ASM_REWRITE_TAC[]
QED

Theorem modu_fourier_inv_le:
  !g x. cintegrable g ==> modu (fourier_inv g x) <= rint (\xi. modu (g xi))
Proof
  rpt strip_tac >> rewrite_tac[fourier_inv_alt] >>
  MATCH_MP_TAC modu_cint_exp_le >> ASM_REWRITE_TAC[]
QED

Theorem cmeasurable_exp_phase:
  !h c. cborel h ==>
        cmeasurable (borel CROSS borel)
          (\p. exp (i * complex_of_real (c * FST p * SND p)) * h (SND p))
Proof
  rpt strip_tac >>
  qspecl_then [`borel CROSS borel`,
               `\p. exp (i * complex_of_real (c * FST p * SND p))`,
               `\p. h (SND p)`] mp_tac cmeasurable_mul >>
  BETA_TAC >> disch_then MATCH_MP_TAC >>
  rewrite_tac[sigma_algebra_borel2] >> conj_tac
  >- (qspecl_then [`borel CROSS borel`, `\p. c * FST p * SND p`]
        mp_tac cmeasurable_exp_i >>
      BETA_TAC >> disch_then MATCH_MP_TAC >>
      rewrite_tac[sigma_algebra_borel2, borel2_phase]) >>
  MATCH_MP_TAC (BETA_RULE (ISPECL [``borel CROSS borel``, ``borel``,
                                   ``SND : real#real->real``,
                                   ``h : real -> complex``] cmeasurable_comp)) >>
  fs[cborel_cmeasurable, borel2_SND]
QED

Theorem cborel_cint_exp_phase:
  !h c. cintegrable h ==>
        cborel (\x. cint (\y. exp (i * complex_of_real (c * x * y)) * h y))
Proof
  rpt strip_tac >>
  `cmeasurable (borel CROSS borel)
     (\p. exp (i * complex_of_real (c * FST p * SND p)) * h (SND p))`
    by (MATCH_MP_TAC cmeasurable_exp_phase >> fs[cintegrable_def]) >>
  `!x. cintegrable (\y. exp (i * complex_of_real (c * x * y)) * h y)`
    by (gen_tac >> MATCH_MP_TAC cintegrable_exp_lin >> ASM_REWRITE_TAC[]) >>
  rewrite_tac[cborel_def] >> BETA_TAC >> rewrite_tac[RE_CINT, IM_CINT] >>
  fs[cmeasurable_def, cintegrable_iff] >> conj_tac >| [
    qspec_then `\p. RE (exp (i * complex_of_real (c * FST p * SND p)) *
                        h (SND p))` mp_tac rint_param_measurable,
    qspec_then `\p. IM (exp (i * complex_of_real (c * FST p * SND p)) *
                        h (SND p))` mp_tac rint_param_measurable] >>
  BETA_TAC >> rewrite_tac[pairTheory.FST, pairTheory.SND] >>
  disch_then MATCH_MP_TAC >>
  ASM_REWRITE_TAC[]
QED

Theorem cborel_fourier:
  !h. cintegrable h ==> cborel (fourier h)
Proof
  rpt strip_tac >>
  `fourier h =
   (\xi. cint (\x. exp (i * complex_of_real (-(2 * pi) * xi * x)) * h x))`
    by (rewrite_tac[FUN_EQ_THM] >> BETA_TAC >> rewrite_tac[fourier_alt]) >>
  pop_assum SUBST1_TAC >> MATCH_MP_TAC cborel_cint_exp_phase >>
  ASM_REWRITE_TAC[]
QED

Theorem cborel_fourier_inv:
  !g. cintegrable g ==> cborel (fourier_inv g)
Proof
  rpt strip_tac >>
  `fourier_inv g =
   (\x. cint (\xi. exp (i * complex_of_real (2 * pi * x * xi)) * g xi))`
    by (rewrite_tac[FUN_EQ_THM] >> BETA_TAC >> rewrite_tac[fourier_inv_alt]) >>
  pop_assum SUBST1_TAC >> MATCH_MP_TAC cborel_cint_exp_phase >>
  ASM_REWRITE_TAC[]
QED

Theorem conj_exp_i:
  !t. conj (exp (i * complex_of_real t)) = exp (i * complex_of_real (-t))
Proof
  gen_tac >> rewrite_tac[exp_i_of_real, conj, RE_PAIR, IM_PAIR, COS_NEG, SIN_NEG]
QED

Theorem cmul_rot[local]:
  !(a:complex) (b:complex) (c:complex). a * b * c = b * (a * c)
Proof
  metis_tac[COMPLEX_MUL_ASSOC, COMPLEX_MUL_COMM]
QED

(* The pairing <F h, G> = <h, F^-1 G> for h, G in L^1 (Fubini).             *)
Theorem fourier_pairing:
  !h G. cintegrable h /\ cintegrable G ==>
        cintegrable (\xi. fourier h xi * conj (G xi)) /\
        cintegrable (\x. h x * conj (fourier_inv G x)) /\
        cint (\xi. fourier h xi * conj (G xi)) =
        cint (\x. h x * conj (fourier_inv G x))
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`\p. exp (i * complex_of_real (-(2 * pi) * FST p * SND p)) *
                    h (SND p) * conj (G (FST p))`,
               `\xi. modu (G xi)`, `\x. modu (h x)`] mp_tac cfubini >>
  BETA_TAC >> rewrite_tac[pairTheory.FST, pairTheory.SND] >>
  impl_tac >- (
    rpt conj_tac
    >- (qspecl_then [`borel CROSS borel`,
          `\p. exp (i * complex_of_real (-(2 * pi) * FST p * SND p)) *
               h (SND p)`,
          `\p. conj (G (FST p))`] mp_tac cmeasurable_mul >>
        BETA_TAC >> disch_then MATCH_MP_TAC >>
        rewrite_tac[sigma_algebra_borel2] >> conj_tac
        >- (MATCH_MP_TAC cmeasurable_exp_phase >> fs[cintegrable_def]) >>
        qspecl_then [`borel CROSS borel`, `\p. G (FST p)`] mp_tac
          cmeasurable_conj >>
        BETA_TAC >> disch_then MATCH_MP_TAC >>
        rewrite_tac[sigma_algebra_borel2] >>
        MATCH_MP_TAC (BETA_RULE (ISPECL [``borel CROSS borel``, ``borel``,
                                   ``FST : real#real->real``,
                                   ``G : real -> complex``] cmeasurable_comp)) >>
        fs[cintegrable_def, cborel_cmeasurable, borel2_FST])
    >- (MATCH_MP_TAC cintegrable_modu >> ASM_REWRITE_TAC[])
    >- (MATCH_MP_TAC cintegrable_modu >> ASM_REWRITE_TAC[])
    >- rewrite_tac[MODU_POS]
    >- rewrite_tac[MODU_POS] >>
    rpt gen_tac >> rewrite_tac[MODU_MUL, modu_exp_i, MODU_CONJ, REAL_MUL_LID] >>
    `modu (h y) * modu (G x) = modu (G x) * modu (h y)`
      by MATCH_ACCEPT_TAC REAL_MUL_COMM >>
    ASM_REWRITE_TAC[REAL_LE_REFL]) >>
  strip_tac >>
  `!xi. cint (\x. exp (i * complex_of_real (-(2 * pi) * xi * x)) * h x *
                  conj (G xi)) =
        fourier h xi * conj (G xi)`
    by (gen_tac >> rewrite_tac[fourier_alt] >>
        `cint (\x. exp (i * complex_of_real (-(2 * pi) * xi * x)) * h x *
                   conj (G xi)) =
         cint (\x. conj (G xi) *
                   (exp (i * complex_of_real (-(2 * pi) * xi * x)) * h x))`
          by (MATCH_MP_TAC cint_cong >> BETA_TAC >> gen_tac >>
              MATCH_ACCEPT_TAC COMPLEX_MUL_COMM) >>
        pop_assum SUBST1_TAC >>
        qspecl_then [`\x. exp (i * complex_of_real (-(2 * pi) * xi * x)) * h x`,
                     `conj (G xi)`] mp_tac cint_cmul >>
        BETA_TAC >>
        impl_tac >- (MATCH_MP_TAC cintegrable_exp_lin >> ASM_REWRITE_TAC[]) >>
        strip_tac >> ASM_REWRITE_TAC[] >> MATCH_ACCEPT_TAC COMPLEX_MUL_COMM) >>
  `!x. cint (\xi. exp (i * complex_of_real (-(2 * pi) * xi * x)) * h x *
                  conj (G xi)) =
       h x * conj (fourier_inv G x)`
    by (gen_tac >> rewrite_tac[fourier_inv_alt] >>
        `cint (\xi. exp (i * complex_of_real (-(2 * pi) * xi * x)) * h x *
                    conj (G xi)) =
         cint (\xi. h x *
                    conj (exp (i * complex_of_real (2 * pi * x * xi)) * G xi))`
          by (MATCH_MP_TAC cint_cong >> BETA_TAC >> qx_gen_tac `xi` >>
              rewrite_tac[CONJ_MUL, conj_exp_i] >>
              `((-(2 * pi) * xi * x) : real) = -(2 * pi * x * xi)`
                by REAL_ARITH_TAC >>
              ASM_REWRITE_TAC[cmul_rot]) >>
        pop_assum SUBST1_TAC >>
        qspec_then `\xi. exp (i * complex_of_real (2 * pi * x * xi)) * G xi`
          mp_tac cint_conj >>
        BETA_TAC >>
        impl_tac >- (MATCH_MP_TAC cintegrable_exp_lin >> ASM_REWRITE_TAC[]) >>
        strip_tac >>
        qspecl_then [`\xi. conj (exp (i * complex_of_real (2 * pi * x * xi)) *
                                 G xi)`, `h x`] mp_tac cint_cmul >>
        BETA_TAC >> ASM_REWRITE_TAC[] >> strip_tac >> ASM_REWRITE_TAC[]) >>
  qpat_x_assum `!xi. _ = fourier h xi * _` (fn th1 =>
    qpat_x_assum `!x. _ = h x * _` (fn th2 =>
      RULE_ASSUM_TAC (REWRITE_RULE [th1, th2]))) >>
  ASM_REWRITE_TAC[]
QED

Theorem exp_i_add:
  !a b. exp (i * complex_of_real a) * exp (i * complex_of_real b) =
        exp (i * complex_of_real (a + b))
Proof
  rpt gen_tac >>
  rewrite_tac[GSYM COMPLEX_EXP_ADD, GSYM COMPLEX_ADD_LDISTRIB,
              COMPLEX_OF_REAL_ADD]
QED

Theorem poisson_ft_field[local]:
  !(e:real) (t:real). 0 < e ==>
        2 * (2 * pi * e) / ((2 * pi * e) pow 2 + (2 * pi * t) pow 2) =
        e / (pi * (e pow 2 + t pow 2))
Proof
  rpt strip_tac >>
  `0 < e pow 2 + t pow 2`
    by (MATCH_MP_TAC REAL_LTE_ADD >> rewrite_tac[REAL_LE_POW2] >>
        MATCH_MP_TAC REAL_POW_LT >> ASM_REWRITE_TAC[]) >>
  `pi <> 0 /\ e pow 2 + t pow 2 <> 0`
    by (assume_tac PI_POS >> rpt (pop_assum mp_tac) >> REAL_ARITH_TAC) >>
  rpt (qpat_x_assum `0 < _` kall_tac) >> rpt (pop_assum mp_tac) >>
  RealField.REAL_FIELD_TAC
QED

Theorem poisson_ft:
  !e t. 0 < e ==>
    cintegrable (\xi. exp (i * complex_of_real (2 * pi * t * xi)) *
                      complex_of_real (exp (-(2 * pi * e * abs xi)))) /\
    cint (\xi. exp (i * complex_of_real (2 * pi * t * xi)) *
               complex_of_real (exp (-(2 * pi * e * abs xi)))) =
    complex_of_real (e / (pi * (e pow 2 + t pow 2)))
Proof
  rpt gen_tac >> strip_tac >>
  `0 < 2 * pi * e`
    by (MATCH_MP_TAC REAL_LT_MUL >> ASM_REWRITE_TAC[] >>
        MATCH_MP_TAC REAL_LT_MUL >> rewrite_tac[PI_POS] >> REAL_ARITH_TAC) >>
  qspecl_then [`2 * pi * e`, `2 * pi * t`] mp_tac rint_exp_abs_cos >>
  qspecl_then [`2 * pi * e`, `2 * pi * t`] mp_tac rint_exp_abs_sin >>
  ASM_REWRITE_TAC[] >> rpt (disch_then strip_assume_tac) >>
  `(\xi. RE (exp (i * complex_of_real (2 * pi * t * xi)) *
             complex_of_real (exp (-(2 * pi * e * abs xi))))) =
   (\s. exp (-(2 * pi * e * abs s)) * cos (2 * pi * t * s)) /\
   (\xi. IM (exp (i * complex_of_real (2 * pi * t * xi)) *
             complex_of_real (exp (-(2 * pi * e * abs xi))))) =
   (\s. exp (-(2 * pi * e * abs s)) * sin (2 * pi * t * s))`
    by (rewrite_tac[FUN_EQ_THM] >> BETA_TAC >>
        rewrite_tac[RE_MUL, IM_MUL, RE_EXP_I, IM_EXP_I, RE_COMPLEX_OF_REAL,
                    IM_COMPLEX_OF_REAL, REAL_MUL_RZERO, REAL_SUB_RZERO,
                    REAL_ADD_LID] >>
        rpt strip_tac >> MATCH_ACCEPT_TAC REAL_MUL_COMM) >>
  conj_tac >- (
    rewrite_tac[cintegrable_iff, cborel_def] >> BETA_TAC >> ASM_REWRITE_TAC[] >>
    conj_tac >> MATCH_MP_TAC rintegrable_measurable >> ASM_REWRITE_TAC[]) >>
  MATCH_MP_TAC cint_eq >> BETA_TAC >>
  ASM_REWRITE_TAC[RE_COMPLEX_OF_REAL, IM_COMPLEX_OF_REAL] >>
  MATCH_MP_TAC poisson_ft_field >> ASM_REWRITE_TAC[]
QED
Theorem bm_abs_eta[local]:
  abs IN borel_measurable borel
Proof
  ACCEPT_TAC (CONV_RULE (DEPTH_CONV ETA_CONV) (BETA_RULE (MATCH_MP bm_abs bm_id)))
QED

(* Borel measurability of real functions built from constants, the identity, *)
(* +, -, *, exp, abs, pow, cos and sin.                                       *)
val bm_tac =
  rpt (FIRST [MATCH_ACCEPT_TAC bm_const, MATCH_ACCEPT_TAC bm_id,
              MATCH_ACCEPT_TAC bm_abs_eta, CONJ_TAC,
              HO_MATCH_MP_TAC bm_add, HO_MATCH_MP_TAC bm_sub,
              HO_MATCH_MP_TAC bm_mul, HO_MATCH_MP_TAC bm_neg,
              HO_MATCH_MP_TAC bm_exp, HO_MATCH_MP_TAC bm_cos,
              HO_MATCH_MP_TAC bm_sin, HO_MATCH_MP_TAC bm_abs,
              HO_MATCH_MP_TAC bm_pow]);

(* The inverse transform of fourier h times the Poisson weight is the        *)
(* Poisson average of h (the pairing with exp (2 pi i x xi) times the        *)
(* weight, and poisson_ft).                                                   *)
Theorem fourier_inv_poisson:
  !h e x. cintegrable h /\ 0 < e ==>
    fourier_inv (\xi. fourier h xi *
                      complex_of_real (exp (-(2 * pi * e * abs xi)))) x =
    cint (\y. h y * complex_of_real (e / (pi * (e pow 2 + (y - x) pow 2))))
Proof
  rpt strip_tac >>
  `0 < 2 * pi * e`
    by (MATCH_MP_TAC REAL_LT_MUL >> ASM_REWRITE_TAC[] >>
        MATCH_MP_TAC REAL_LT_MUL >> rewrite_tac[PI_POS] >> REAL_ARITH_TAC) >>
  `cintegrable (\xi. exp (i * complex_of_real (-(2 * pi * xi * x))) *
                     complex_of_real (exp (-(2 * pi * e * abs xi))))`
    by (qspecl_then [`\xi. complex_of_real (exp (-(2 * pi * e * abs xi)))`,
                     `\xi. -(2 * pi * xi * x)`] mp_tac cintegrable_exp_mul >>
        BETA_TAC >> disch_then MATCH_MP_TAC >> conj_tac
        >- (HO_MATCH_MP_TAC cintegrable_of_real >>
            qspec_then `2 * pi * e` mp_tac rint_exp_abs >> ASM_REWRITE_TAC[] >>
            strip_tac >> ASM_REWRITE_TAC[]) >>
        bm_tac) >>
  qspecl_then [`h`, `\xi. exp (i * complex_of_real (-(2 * pi * xi * x))) *
                          complex_of_real (exp (-(2 * pi * e * abs xi)))`]
    mp_tac fourier_pairing >>
  ASM_REWRITE_TAC[] >> BETA_TAC >> strip_tac >>
  `!y. fourier_inv (\xi. exp (i * complex_of_real (-(2 * pi * xi * x))) *
                         complex_of_real (exp (-(2 * pi * e * abs xi)))) y =
       complex_of_real (e / (pi * (e pow 2 + (y - x) pow 2)))`
    by (gen_tac >> rewrite_tac[fourier_inv_def] >> BETA_TAC >>
        qspecl_then [`e`, `y - x`] mp_tac poisson_ft >> ASM_REWRITE_TAC[] >>
        disch_then (SUBST1_TAC o SYM o CONJUNCT2) >>
        MATCH_MP_TAC cint_cong >> qx_gen_tac `s` >> BETA_TAC >>
        rewrite_tac[COMPLEX_MUL_ASSOC, exp_i_add] >>
        `((2 * pi * s * y + -(2 * pi * s * x)) : real) =
         2 * pi * (y - x) * s` by RealField.REAL_FIELD_TAC >>
        ASM_REWRITE_TAC[]) >>
  `fourier_inv (\xi. fourier h xi *
                     complex_of_real (exp (-(2 * pi * e * abs xi)))) x =
   cint (\xi. fourier h xi *
              conj (exp (i * complex_of_real (-(2 * pi * xi * x))) *
                    complex_of_real (exp (-(2 * pi * e * abs xi)))))`
    by (rewrite_tac[fourier_inv_def] >> BETA_TAC >> MATCH_MP_TAC cint_cong >>
        qx_gen_tac `s` >> BETA_TAC >>
        rewrite_tac[CONJ_MUL, conj_exp_i, REAL_NEG_NEG, CONJ_REAL_REFL] >>
        metis_tac[COMPLEX_MUL_ASSOC, COMPLEX_MUL_COMM]) >>
  pop_assum SUBST1_TAC >>
  qpat_x_assum `cint _ = cint _` SUBST1_TAC >>
  ASM_REWRITE_TAC[CONJ_REAL_REFL]
QED
(* ------------------------------------------------------------------------- *)
(* The Poisson kernel e / (pi (e^2 + t^2)): bounds and measurability; bounded *)
(* Borel multipliers of integrable functions; Tonelli for u y k (y - x).     *)
(* ------------------------------------------------------------------------- *)

Theorem kernel_bounds:
  !e t. 0 < e ==>
        0 < e / (pi * (e pow 2 + t pow 2)) /\
        e / (pi * (e pow 2 + t pow 2)) <= 1 / (pi * e)
Proof
  rpt gen_tac >> strip_tac >>
  `0 < e pow 2 + t pow 2`
    by (MATCH_MP_TAC REAL_LTE_ADD >> rewrite_tac[REAL_LE_POW2] >>
        MATCH_MP_TAC REAL_POW_LT >> ASM_REWRITE_TAC[]) >>
  `0 < pi * (e pow 2 + t pow 2) /\ 0 < pi * e`
    by (conj_tac >> MATCH_MP_TAC REAL_LT_MUL >> ASM_REWRITE_TAC[PI_POS]) >>
  conj_tac >- (MATCH_MP_TAC REAL_LT_DIV >> ASM_REWRITE_TAC[]) >>
  `1 / (pi * e) - e / (pi * (e pow 2 + t pow 2)) =
   t pow 2 / ((pi * e) * (e pow 2 + t pow 2))`
    by (`pi <> 0 /\ e <> 0 /\ e pow 2 + t pow 2 <> 0`
          by (assume_tac PI_POS >> rpt (pop_assum mp_tac) >> REAL_ARITH_TAC) >>
        rpt (qpat_x_assum `0 < _` kall_tac) >> rpt (pop_assum mp_tac) >>
        RealField.REAL_FIELD_TAC) >>
  ONCE_REWRITE_TAC[GSYM REAL_SUB_LE] >> pop_assum SUBST1_TAC >>
  MATCH_MP_TAC REAL_LE_DIV >> rewrite_tac[REAL_LE_POW2] >>
  MATCH_MP_TAC REAL_LT_IMP_LE >> MATCH_MP_TAC REAL_LT_MUL >>
  ASM_REWRITE_TAC[]
QED

Theorem kernel_borel:
  !e. 0 < e ==> (\t. e / (pi * (e pow 2 + t pow 2))) IN borel_measurable borel
Proof
  rpt strip_tac >> MATCH_MP_TAC rintegrable_measurable >>
  qspecl_then [`e`, `0`] mp_tac integral_poisson_kernel >>
  ASM_REWRITE_TAC[REAL_SUB_RZERO] >> strip_tac
QED

Theorem borel2_diff:
  !g. g IN borel_measurable borel ==>
      (\p. g (SND p - FST p)) IN borel_measurable (borel CROSS borel)
Proof
  rpt strip_tac >>
  `(\p:real#real. g (SND p - FST p)) = g o (\p. SND p - FST p)`
    by rw[FUN_EQ_THM] >>
  pop_assum SUBST1_TAC >> MATCH_MP_TAC MEASURABLE_COMP >>
  qexists_tac `borel` >> ASM_REWRITE_TAC[] >>
  MATCH_MP_TAC in_borel_measurable_sub >> qexistsl_tac [`SND`, `FST`] >>
  rewrite_tac[sigma_algebra_borel2, borel2_SND, borel2_FST] >> BETA_TAC >>
  rewrite_tac[]
QED

Theorem rintegrable_mul_bounded:
  !f k B. rintegrable f /\ k IN borel_measurable borel /\
          (!y. abs (k y) <= B) ==> rintegrable (\y. f y * k y)
Proof
  rpt strip_tac >> MATCH_MP_TAC rintegrable_bound >>
  qexists_tac `\y. abs (f y) * B` >> rpt conj_tac
  >- (HO_MATCH_MP_TAC bm_mul >> ASM_REWRITE_TAC[] >>
      MATCH_MP_TAC rintegrable_measurable >> ASM_REWRITE_TAC[])
  >- (HO_MATCH_MP_TAC rintegrable_mulc >> HO_MATCH_MP_TAC rintegrable_abs >>
      ASM_REWRITE_TAC[]) >>
  BETA_TAC >> gen_tac >> rewrite_tac[ABS_MUL] >>
  MATCH_MP_TAC REAL_LE_LMUL_IMP >> ASM_REWRITE_TAC[ABS_POS]
QED

Theorem cintegrable_mul_bounded:
  !h k B. cintegrable h /\ k IN borel_measurable borel /\
          (!y. abs (k y) <= B) ==>
          cintegrable (\y. h y * complex_of_real (k y))
Proof
  rpt strip_tac >> MATCH_MP_TAC cintegrable_bound >>
  qexists_tac `\y. modu (h y) * B` >> rpt conj_tac
  >- (rewrite_tac[cborel_cmeasurable] >>
      qspecl_then [`borel`, `h`, `\y. complex_of_real (k y)`] mp_tac
        cmeasurable_mul >>
      BETA_TAC >> disch_then MATCH_MP_TAC >>
      rewrite_tac[sigma_algebra_borel] >> conj_tac
      >- fs[cintegrable_def, cborel_cmeasurable] >>
      HO_MATCH_MP_TAC cmeasurable_of_real >>
      ASM_REWRITE_TAC[sigma_algebra_borel])
  >- (HO_MATCH_MP_TAC rintegrable_mulc >> MATCH_MP_TAC cintegrable_modu >>
      ASM_REWRITE_TAC[]) >>
  BETA_TAC >> gen_tac >> rewrite_tac[MODU_MUL, MODU_REAL] >>
  MATCH_MP_TAC REAL_LE_LMUL_IMP >> ASM_REWRITE_TAC[MODU_POS]
QED

Theorem am_gm_kernel:
  !(a:real) (b:real) (k:real).
    0 <= k ==> 2 * (a * (b * k)) <= a pow 2 * k + b pow 2 * k
Proof
  rpt strip_tac >>
  `0 <= (a - b) pow 2 * k`
    by (MATCH_MP_TAC REAL_LE_MUL >> ASM_REWRITE_TAC[REAL_LE_POW2]) >>
  `(a - b) pow 2 * k = a pow 2 * k + b pow 2 * k - 2 * (a * (b * k))`
    by RealField.REAL_FIELD_TAC >>
  pop_assum SUBST_ALL_TAC >> pop_assum mp_tac >> REAL_ARITH_TAC
QED
(* Tonelli for the nonnegative u y k (y - x): integrating first in x gives    *)
(* u y, so the x-integral of the y-integrals is the integral of u.           *)
Theorem poisson_tonelli:
  !u e. rintegrable u /\ (!y. 0 <= u y) /\ 0 < e ==>
        rintegrable
          (\x. rint (\y. u y * (e / (pi * (e pow 2 + (y - x) pow 2))))) /\
        rint (\x. rint (\y. u y * (e / (pi * (e pow 2 + (y - x) pow 2))))) =
        rint u
Proof
  rpt gen_tac >> strip_tac >>
  `!t. 0 <= e / (pi * (e pow 2 + t pow 2)) /\
       abs (e / (pi * (e pow 2 + t pow 2))) <= 1 / (pi * e)`
    by (gen_tac >> qspecl_then [`e`, `t`] mp_tac kernel_bounds >>
        ASM_REWRITE_TAC[] >> strip_tac >>
        `0 <= e / (pi * (e pow 2 + t pow 2))`
          by (MATCH_MP_TAC REAL_LT_IMP_LE >> ASM_REWRITE_TAC[]) >>
        `abs (e / (pi * (e pow 2 + t pow 2))) =
         e / (pi * (e pow 2 + t pow 2))` by ASM_REWRITE_TAC[ABS_REFL] >>
        ASM_REWRITE_TAC[]) >>
  `u IN borel_measurable borel`
    by (MATCH_MP_TAC rintegrable_measurable >> ASM_REWRITE_TAC[]) >>
  `(\t. e / (pi * (e pow 2 + t pow 2))) IN borel_measurable borel`
    by (MATCH_MP_TAC kernel_borel >> ASM_REWRITE_TAC[]) >>
  `(\p. u (SND p) * (e / (pi * (e pow 2 + (SND p - FST p) pow 2)))) IN
   borel_measurable (borel CROSS borel)`
    by (HO_MATCH_MP_TAC in_borel_measurable_mul2 >>
        rewrite_tac[sigma_algebra_borel2] >> conj_tac
        >- (MATCH_MP_TAC borel2_snd >> ASM_REWRITE_TAC[]) >>
        MP_TAC (BETA_RULE (ISPEC ``\t:real. (e:real) / (pi * (e pow 2 + t pow 2))``
                                 borel2_diff)) >>
        ASM_REWRITE_TAC[]) >>
  `!x. rintegrable (\y. u y * (e / (pi * (e pow 2 + (y - x) pow 2))))`
    by (gen_tac >> HO_MATCH_MP_TAC rintegrable_mul_bounded >>
        qexists_tac `1 / (pi * e)` >> ASM_REWRITE_TAC[] >>
        MATCH_MP_TAC rintegrable_measurable >>
        qspecl_then [`e`, `x`] mp_tac integral_poisson_kernel >>
        ASM_REWRITE_TAC[] >> strip_tac) >>
  `!y. rintegrable (\x. u y * (e / (pi * (e pow 2 + (y - x) pow 2)))) /\
       rint (\x. u y * (e / (pi * (e pow 2 + (y - x) pow 2)))) = u y`
    by (gen_tac >> qspecl_then [`e`, `y`] mp_tac integral_poisson_kernel >>
        ASM_REWRITE_TAC[] >> strip_tac >>
        qspecl_then [`\x. e / (pi * (e pow 2 + (y - x) pow 2))`, `u y`]
          mp_tac rint_cmul >>
        BETA_TAC >> ASM_REWRITE_TAC[REAL_MUL_RID]) >>
  `!y. pos_fn_integral lborel
         (\x. Normal (u y * (e / (pi * (e pow 2 + (y - x) pow 2))))) =
       Normal (u y)`
    by (gen_tac >>
        qspec_then `\x. u y * (e / (pi * (e pow 2 + (y - x) pow 2)))`
          mp_tac rint_pos_fn >>
        rewrite_tac[o_DEF] >> BETA_TAC >> ASM_REWRITE_TAC[] >>
        impl_tac >- (gen_tac >> MATCH_MP_TAC REAL_LE_MUL >> ASM_REWRITE_TAC[]) >>
        disch_then SUBST1_TAC >> ASM_REWRITE_TAC[]) >>
  `!x. pos_fn_integral lborel
         (\y. Normal (u y * (e / (pi * (e pow 2 + (y - x) pow 2))))) =
       Normal (rint (\y. u y * (e / (pi * (e pow 2 + (y - x) pow 2)))))`
    by (gen_tac >>
        qspec_then `\y. u y * (e / (pi * (e pow 2 + (y - x) pow 2)))`
          mp_tac rint_pos_fn >>
        rewrite_tac[o_DEF] >> BETA_TAC >> ASM_REWRITE_TAC[] >>
        disch_then MATCH_MP_TAC >>
        gen_tac >> MATCH_MP_TAC REAL_LE_MUL >> ASM_REWRITE_TAC[]) >>
  qspec_then `Normal o (\p. u (SND p) *
                (e / (pi * (e pow 2 + (SND p - FST p) pow 2))))`
    mp_tac tonelli_lborel >>
  impl_tac >- (
    conj_tac >- (MATCH_MP_TAC normal_measurable >>
                 ASM_REWRITE_TAC[sigma_algebra_borel2]) >>
    gen_tac >> rewrite_tac[o_THM] >> BETA_TAC >>
    rewrite_tac[extreal_of_num_def, extreal_le_eq] >>
    MATCH_MP_TAC REAL_LE_MUL >> ASM_REWRITE_TAC[]) >>
  rewrite_tac[o_THM] >> BETA_TAC >>
  rewrite_tac[pairTheory.FST, pairTheory.SND] >> strip_tac >>
  qpat_x_assum `pos_fn_integral _ _ = pos_fn_integral _ _` mp_tac >>
  ASM_REWRITE_TAC[] >>
  `pos_fn_integral lborel (\y. Normal (u y)) = Normal (rint u)`
    by (qspec_then `u` mp_tac rint_pos_fn >> ASM_REWRITE_TAC[o_DEF]) >>
  pop_assum SUBST1_TAC >> strip_tac >>
  `(\x. rint (\y. u y * (e / (pi * (e pow 2 + (y - x) pow 2))))) IN
   borel_measurable borel`
    by (qspec_then `\p. u (SND p) *
                      (e / (pi * (e pow 2 + (SND p - FST p) pow 2)))`
          mp_tac rint_param_measurable >>
        BETA_TAC >> rewrite_tac[pairTheory.FST, pairTheory.SND] >>
        ASM_REWRITE_TAC[]) >>
  `!x. 0 <= rint (\y. u y * (e / (pi * (e pow 2 + (y - x) pow 2))))`
    by (gen_tac >> MATCH_MP_TAC rint_nonneg >> BETA_TAC >> gen_tac >>
        MATCH_MP_TAC REAL_LE_MUL >> ASM_REWRITE_TAC[]) >>
  `rintegrable (\x. rint (\y. u y * (e / (pi * (e pow 2 + (y - x) pow 2)))))`
    by (MATCH_MP_TAC rintegrable_pos >> ASM_REWRITE_TAC[o_DEF] >>
        BETA_TAC >> ASM_REWRITE_TAC[] >>
        qpat_x_assum `Normal _ = _` (SUBST1_TAC o SYM) >>
        rewrite_tac[extreal_not_infty]) >>
  ASM_REWRITE_TAC[] >>
  qspec_then `\x. rint (\y. u y * (e / (pi * (e pow 2 + (y - x) pow 2))))`
    mp_tac rint_pos_fn >>
  rewrite_tac[o_DEF] >> BETA_TAC >> ASM_REWRITE_TAC[] >>
  qpat_x_assum `Normal _ = _` (fn th => rewrite_tac[GSYM th, extreal_11]) >>
  disch_then (ACCEPT_TAC o SYM)
QED
Theorem re_le_modu:
  !z. RE z <= modu z
Proof
  gen_tac >> MATCH_MP_TAC REAL_LE_TRANS >> qexists_tac `abs (RE z)` >>
  rewrite_tac[ABS_LE, RE_IM_LE_MODU]
QED

(* Plancherel with the Poisson weight exp (-2 pi e |xi|): the pairing of     *)
(* fourier h with fourier h times the weight is the pairing of h with its    *)
(* Poisson average (fourier_pairing, fourier_inv_poisson), and Schur's test  *)
(* with the kernel (am_gm_kernel, poisson_tonelli) bounds it by ||h||^2.     *)
Theorem plancherel_reg:
  !h e. cintegrable h /\ cL2 h /\ 0 < e ==>
        rintegrable (\xi. modu (fourier h xi) pow 2 *
                          exp (-(2 * pi * e * abs xi))) /\
        rint (\xi. modu (fourier h xi) pow 2 * exp (-(2 * pi * e * abs xi))) <=
        rint (\x. modu (h x) pow 2)
Proof
  rpt gen_tac >> strip_tac >>
  `0 < 2 * pi * e`
    by (MATCH_MP_TAC REAL_LT_MUL >> ASM_REWRITE_TAC[] >>
        MATCH_MP_TAC REAL_LT_MUL >> rewrite_tac[PI_POS] >> REAL_ARITH_TAC) >>
  `!t. 0 <= e / (pi * (e pow 2 + t pow 2)) /\
       abs (e / (pi * (e pow 2 + t pow 2))) <= 1 / (pi * e)`
    by (gen_tac >> qspecl_then [`e`, `t`] mp_tac kernel_bounds >>
        ASM_REWRITE_TAC[] >> strip_tac >>
        `0 <= e / (pi * (e pow 2 + t pow 2))`
          by (MATCH_MP_TAC REAL_LT_IMP_LE >> ASM_REWRITE_TAC[]) >>
        `abs (e / (pi * (e pow 2 + t pow 2))) =
         e / (pi * (e pow 2 + t pow 2))` by ASM_REWRITE_TAC[ABS_REFL] >>
        ASM_REWRITE_TAC[]) >>
  `rintegrable (\x. modu (h x))`
    by (MATCH_MP_TAC cintegrable_modu >> ASM_REWRITE_TAC[]) >>
  `rintegrable (\x. modu (h x) pow 2)` by fs[cL2_def, rintegrable_def] >>
  `!t:real. abs (exp t) = exp t`
    by (gen_tac >> rewrite_tac[ABS_REFL] >> MATCH_MP_TAC REAL_LT_IMP_LE >>
        rewrite_tac[EXP_POS_LT]) >>
  `cintegrable (\xi. fourier h xi *
                     complex_of_real (exp (-(2 * pi * e * abs xi))))`
    by (MATCH_MP_TAC cintegrable_bound >>
        qexists_tac `\xi. rint (\x. modu (h x)) * exp (-(2 * pi * e * abs xi))` >>
        rpt conj_tac
        >- (rewrite_tac[cborel_cmeasurable] >>
            qspecl_then [`borel`, `fourier h`,
                         `\xi. complex_of_real (exp (-(2 * pi * e * abs xi)))`]
              mp_tac cmeasurable_mul >>
            BETA_TAC >> disch_then MATCH_MP_TAC >>
            rewrite_tac[sigma_algebra_borel] >> conj_tac
            >- (rewrite_tac[GSYM cborel_cmeasurable] >>
                MATCH_MP_TAC cborel_fourier >> ASM_REWRITE_TAC[]) >>
            HO_MATCH_MP_TAC cmeasurable_of_real >>
            rewrite_tac[sigma_algebra_borel] >> bm_tac)
        >- (qspec_then `2 * pi * e` mp_tac rint_exp_abs >> ASM_REWRITE_TAC[] >>
            strip_tac >>
            qspecl_then [`\s. exp (-(2 * pi * e * abs s))`,
                         `rint (\x. modu (h x))`] mp_tac rint_cmul >>
            BETA_TAC >> ASM_REWRITE_TAC[] >> strip_tac >> ASM_REWRITE_TAC[]) >>
        BETA_TAC >> gen_tac >> ASM_REWRITE_TAC[MODU_MUL, MODU_REAL] >>
        MATCH_MP_TAC REAL_LE_RMUL_IMP >> conj_tac
        >- (MATCH_MP_TAC REAL_LT_IMP_LE >> rewrite_tac[EXP_POS_LT]) >>
        MATCH_MP_TAC modu_fourier_le >> ASM_REWRITE_TAC[]) >>
  qspecl_then [`h`, `\xi. fourier h xi *
                          complex_of_real (exp (-(2 * pi * e * abs xi)))`]
    mp_tac fourier_pairing >>
  ASM_REWRITE_TAC[] >> BETA_TAC >> strip_tac >>
  `!xi. fourier h xi *
        conj (fourier h xi * complex_of_real (exp (-(2 * pi * e * abs xi)))) =
        complex_of_real (modu (fourier h xi) pow 2 *
                         exp (-(2 * pi * e * abs xi)))`
    by (gen_tac >>
        rewrite_tac[CONJ_MUL, CONJ_REAL_REFL, COMPLEX_MUL_ASSOC,
                    COMPLEX_MUL_RCONJ1, COMPLEX_OF_REAL_MUL]) >>
  `cint (\xi. fourier h xi *
              conj (fourier h xi *
                    complex_of_real (exp (-(2 * pi * e * abs xi))))) =
   complex_of_real
     (rint (\xi. modu (fourier h xi) pow 2 * exp (-(2 * pi * e * abs xi))))`
    by (qspec_then `\xi. modu (fourier h xi) pow 2 *
                         exp (-(2 * pi * e * abs xi))`
          (SUBST1_TAC o SYM o BETA_RULE) cint_of_real >>
        MATCH_MP_TAC cint_cong >> BETA_TAC >> ASM_REWRITE_TAC[]) >>
  `rintegrable (\xi. modu (fourier h xi) pow 2 * exp (-(2 * pi * e * abs xi)))`
    by (qpat_x_assum `cintegrable (\xi. fourier h xi * conj (fourier h xi *
                        complex_of_real (exp (-(2 * pi * e * abs xi)))))`
          mp_tac >>
        ASM_REWRITE_TAC[cintegrable_iff] >> BETA_TAC >>
        rewrite_tac[RE_COMPLEX_OF_REAL] >> strip_tac >> ASM_REWRITE_TAC[]) >>
  ASM_REWRITE_TAC[] >>
  `!x. cintegrable
         (\y. h y * complex_of_real (e / (pi * (e pow 2 + (y - x) pow 2))))`
    by (gen_tac >> HO_MATCH_MP_TAC cintegrable_mul_bounded >>
        qexists_tac `1 / (pi * e)` >> ASM_REWRITE_TAC[] >>
        MATCH_MP_TAC rintegrable_measurable >>
        qspecl_then [`e`, `x`] mp_tac integral_poisson_kernel >>
        ASM_REWRITE_TAC[] >> strip_tac) >>
  `!x. modu (cint (\y. h y *
                 complex_of_real (e / (pi * (e pow 2 + (y - x) pow 2))))) <=
       rint (\y. modu (h y) * (e / (pi * (e pow 2 + (y - x) pow 2))))`
    by (gen_tac >>
        qspec_then `\y. h y * complex_of_real
                              (e / (pi * (e pow 2 + (y - x) pow 2)))`
          mp_tac modu_cint_le >>
        BETA_TAC >> ASM_REWRITE_TAC[MODU_MUL, MODU_REAL] >>
        `!y. abs (e / (pi * (e pow 2 + (y - x) pow 2))) =
             e / (pi * (e pow 2 + (y - x) pow 2))`
          by ASM_REWRITE_TAC[ABS_REFL] >>
        ASM_REWRITE_TAC[]) >>
  `!x. 2 * (modu (h x) *
            rint (\y. modu (h y) * (e / (pi * (e pow 2 + (y - x) pow 2))))) <=
       modu (h x) pow 2 +
       rint (\y. modu (h y) pow 2 * (e / (pi * (e pow 2 + (y - x) pow 2))))`
    by (gen_tac >>
        qspecl_then [`e`, `x`] mp_tac integral_poisson_kernel >>
        ASM_REWRITE_TAC[] >> strip_tac >>
        `(\y. e / (pi * (e pow 2 + (y - x) pow 2))) IN borel_measurable borel`
          by (MATCH_MP_TAC rintegrable_measurable >> ASM_REWRITE_TAC[]) >>
        `rintegrable (\y. modu (h y) * (e / (pi * (e pow 2 + (y - x) pow 2))))`
          by (HO_MATCH_MP_TAC rintegrable_mul_bounded >>
              qexists_tac `1 / (pi * e)` >> ASM_REWRITE_TAC[]) >>
        `rintegrable
           (\y. modu (h y) pow 2 * (e / (pi * (e pow 2 + (y - x) pow 2))))`
          by (HO_MATCH_MP_TAC rintegrable_mul_bounded >>
              qexists_tac `1 / (pi * e)` >> ASM_REWRITE_TAC[]) >>
        qspecl_then [`\y. modu (h y) * (e / (pi * (e pow 2 + (y - x) pow 2)))`,
                     `2 * modu (h x)`] mp_tac rint_cmul >>
        BETA_TAC >> ASM_REWRITE_TAC[] >> rewrite_tac[GSYM REAL_MUL_ASSOC] >>
        strip_tac >>
        qspecl_then [`\y. e / (pi * (e pow 2 + (y - x) pow 2))`,
                     `modu (h x) pow 2`] mp_tac rint_cmul >>
        BETA_TAC >> ASM_REWRITE_TAC[REAL_MUL_RID] >> strip_tac >>
        qspecl_then
          [`\y. modu (h x) pow 2 * (e / (pi * (e pow 2 + (y - x) pow 2)))`,
           `\y. modu (h y) pow 2 * (e / (pi * (e pow 2 + (y - x) pow 2)))`]
          mp_tac rint_add >>
        BETA_TAC >> ASM_REWRITE_TAC[] >> strip_tac >>
        qpat_x_assum `rint _ = 2 * _` (SUBST1_TAC o SYM) >>
        qpat_x_assum `rint _ = modu (h x) pow 2 + _` (SUBST1_TAC o SYM) >>
        MATCH_MP_TAC rint_mono >> ASM_REWRITE_TAC[] >> BETA_TAC >> gen_tac >>
        MATCH_MP_TAC am_gm_kernel >> ASM_REWRITE_TAC[]) >>
  `!x. 2 * (modu (h x) *
            modu (fourier_inv (\xi. fourier h xi *
                     complex_of_real (exp (-(2 * pi * e * abs xi)))) x)) <=
       modu (h x) pow 2 +
       rint (\y. modu (h y) pow 2 * (e / (pi * (e pow 2 + (y - x) pow 2))))`
    by (gen_tac >> qspecl_then [`h`, `e`, `x`] mp_tac fourier_inv_poisson >>
        ASM_REWRITE_TAC[] >> disch_then SUBST1_TAC >> MATCH_MP_TAC REAL_LE_TRANS >>
        qexists_tac `2 * (modu (h x) * rint (\y. modu (h y) *
                       (e / (pi * (e pow 2 + (y - x) pow 2)))))` >>
        ASM_REWRITE_TAC[] >>
        MATCH_MP_TAC REAL_LE_LMUL_IMP >> conj_tac >- REAL_ARITH_TAC >>
        MATCH_MP_TAC REAL_LE_LMUL_IMP >> ASM_REWRITE_TAC[MODU_POS]) >>
  `rintegrable (\x. modu (h x) *
     modu (fourier_inv (\xi. fourier h xi *
             complex_of_real (exp (-(2 * pi * e * abs xi)))) x))`
    by (qpat_x_assum `cintegrable (\x. h x * conj (fourier_inv (\xi. fourier h xi *
             complex_of_real (exp (-(2 * pi * e * abs xi)))) x))`
          (mp_tac o MATCH_MP cintegrable_modu) >>
        BETA_TAC >> rewrite_tac[MODU_MUL, MODU_CONJ]) >>
  qspecl_then [`\x. modu (h x) *
     modu (fourier_inv (\xi. fourier h xi *
             complex_of_real (exp (-(2 * pi * e * abs xi)))) x)`, `2`]
    mp_tac rint_cmul >>
  BETA_TAC >> ASM_REWRITE_TAC[] >> strip_tac >>
  qspecl_then [`\y. modu (h y) pow 2`, `e`] mp_tac poisson_tonelli >>
  BETA_TAC >> ASM_REWRITE_TAC[REAL_LE_POW2] >> strip_tac >>
  qspecl_then [`\x. modu (h x) pow 2`,
     `\x. rint (\y. modu (h y) pow 2 * (e / (pi * (e pow 2 + (y - x) pow 2))))`]
    mp_tac rint_add >>
  BETA_TAC >> ASM_REWRITE_TAC[] >> strip_tac >>
  `2 * rint (\x. modu (h x) *
         modu (fourier_inv (\xi. fourier h xi *
                 complex_of_real (exp (-(2 * pi * e * abs xi)))) x)) <=
   rint (\x. modu (h x) pow 2) + rint (\x. modu (h x) pow 2)`
    by (qpat_x_assum `rint _ = 2 * _` (SUBST1_TAC o SYM) >>
        qpat_x_assum `rint _ = rint _ + rint _` (SUBST1_TAC o SYM) >>
        MATCH_MP_TAC rint_mono >> BETA_TAC >> ASM_REWRITE_TAC[]) >>
  `rint (\xi. modu (fourier h xi) pow 2 * exp (-(2 * pi * e * abs xi))) <=
   rint (\x. modu (h x) *
     modu (fourier_inv (\xi. fourier h xi *
             complex_of_real (exp (-(2 * pi * e * abs xi)))) x))`
    by (`rint (\xi. modu (fourier h xi) pow 2 * exp (-(2 * pi * e * abs xi))) =
         RE (cint (\x. h x * conj (fourier_inv (\xi. fourier h xi *
                 complex_of_real (exp (-(2 * pi * e * abs xi)))) x)))`
          by (qpat_x_assum `cint _ = cint _` (SUBST1_TAC o SYM) >>
              qpat_x_assum `cint _ = complex_of_real _`
                (fn th => rewrite_tac[th, RE_COMPLEX_OF_REAL])) >>
        pop_assum SUBST1_TAC >> MATCH_MP_TAC REAL_LE_TRANS >>
        qexists_tac `modu (cint (\x. h x * conj (fourier_inv (\xi. fourier h xi *
                 complex_of_real (exp (-(2 * pi * e * abs xi)))) x)))` >>
        conj_tac
        >- MATCH_ACCEPT_TAC re_le_modu >>
        qspec_then `\x. h x * conj (fourier_inv (\xi. fourier h xi *
                 complex_of_real (exp (-(2 * pi * e * abs xi)))) x)`
          mp_tac modu_cint_le >>
        BETA_TAC >> ASM_REWRITE_TAC[MODU_MUL, MODU_CONJ]) >>
  pop_assum mp_tac >> qpat_x_assum `2 * _ <= _ + _` mp_tac >>
  MATCH_ACCEPT_TAC
    (REAL_ARITH ``!(r:real) m u. 2 * m <= u + u ==> r <= m ==> r <= u``)
QED
(* c exp (-(2 pi t / (n + 1))) tends to c: 0 <= c - c exp (-u) <= c u.       *)
Theorem exp_decay_lim[local]:
  !c t. 0 <= c /\ 0 <= t ==>
        ((\n. c * exp (-(2 * pi * inv (&SUC n) * t))) --> c) sequentially
Proof
  rpt strip_tac >>
  rewrite_tac[real_topologyTheory.LIM_SEQUENTIALLY, metricTheory.dist] >>
  BETA_TAC >> rpt strip_tac >>
  qspec_then `c * (2 * pi * t) / e` strip_assume_tac SIMP_REAL_ARCH >>
  qexists_tac `n` >> rpt strip_tac >>
  `(0:real) < &SUC n'` by rewrite_tac[REAL_LT, prim_recTheory.LESS_0] >>
  `0 <= 2 * pi * inv (&SUC n') * t`
    by (MATCH_MP_TAC REAL_LE_MUL >> ASM_REWRITE_TAC[] >>
        MATCH_MP_TAC REAL_LE_MUL >> conj_tac
        >- (MATCH_MP_TAC REAL_LE_MUL >> conj_tac >- REAL_ARITH_TAC >>
            MATCH_MP_TAC REAL_LT_IMP_LE >> rewrite_tac[PI_POS]) >>
        MATCH_MP_TAC REAL_LT_IMP_LE >> MATCH_MP_TAC REAL_INV_POS >>
        ASM_REWRITE_TAC[]) >>
  `exp (-(2 * pi * inv (&SUC n') * t)) <= 1`
    by (rewrite_tac[GSYM EXP_0, EXP_MONO_LE] >> pop_assum mp_tac >>
        REAL_ARITH_TAC) >>
  `c * exp (-(2 * pi * inv (&SUC n') * t)) <= c`
    by (qspecl_then [`c`, `exp (-(2 * pi * inv (&SUC n') * t))`, `1`]
          mp_tac REAL_LE_LMUL_IMP >> ASM_REWRITE_TAC[REAL_MUL_RID]) >>
  `c + -(c * (2 * pi * inv (&SUC n') * t)) <=
   c * exp (-(2 * pi * inv (&SUC n') * t))`
    by (qspecl_then [`c`, `1 + -(2 * pi * inv (&SUC n') * t)`,
                     `exp (-(2 * pi * inv (&SUC n') * t))`]
          mp_tac REAL_LE_LMUL_IMP >>
        ASM_REWRITE_TAC[EXP_LE_X_FULL, REAL_ADD_LDISTRIB, REAL_MUL_RID,
                        REAL_MUL_RNEG]) >>
  `c * (2 * pi * t) < e * &SUC n'`
    by (`c * (2 * pi * t) / e < &SUC n'`
          by (MATCH_MP_TAC REAL_LET_TRANS >> qexists_tac `&n` >>
              ASM_REWRITE_TAC[REAL_LT] >>
              qpat_x_assum `n <= n'` mp_tac >> numLib.DECIDE_TAC) >>
        qpat_x_assum `_ / e < _` mp_tac >>
        ASM_SIMP_TAC bool_ss [REAL_LT_LDIV_EQ] >>
        qspecl_then [`e`, `&SUC n'`] (fn th => rewrite_tac[th]) REAL_MUL_COMM) >>
  `c * (2 * pi * inv (&SUC n') * t) < e`
    by (`(c * (2 * pi * inv (&SUC n') * t) : real) = c * (2 * pi * t) / &SUC n'`
          by (rewrite_tac[real_div] >>
              CONV_TAC (AC_CONV (REAL_MUL_ASSOC, REAL_MUL_COMM))) >>
        pop_assum SUBST1_TAC >> ASM_SIMP_TAC bool_ss [REAL_LT_LDIV_EQ]) >>
  qpat_x_assum `c * (2 * pi * inv (&SUC n') * t) < e` mp_tac >>
  qpat_x_assum `c + -_ <= _` mp_tac >>
  qpat_x_assum `c * exp _ <= c` mp_tac >>
  MATCH_ACCEPT_TAC
    (REAL_ARITH ``!(x:real) c y e. x <= c ==> c + -y <= x ==> y < e ==>
                                   abs (x - c) < e``)
QED
(* The Plancherel inequality on L^1 cap L^2: let e = 1 / (n + 1) tend to 0   *)
(* in plancherel_reg (monotone convergence, rint_mono_bound).                *)
Theorem plancherel_le:
  !h. cintegrable h /\ cL2 h ==>
      cL2 (fourier h) /\
      rint (\xi. modu (fourier h xi) pow 2) <= rint (\x. modu (h x) pow 2)
Proof
  gen_tac >> strip_tac >>
  `!n. (0:real) < inv (&SUC n)`
    by (gen_tac >> MATCH_MP_TAC REAL_INV_POS >>
        rewrite_tac[REAL_LT, prim_recTheory.LESS_0]) >>
  qspecl_then [`\xi. modu (fourier h xi) pow 2`,
               `\n xi. modu (fourier h xi) pow 2 *
                       exp (-(2 * pi * inv (&SUC n) * abs xi))`,
               `rint (\x. modu (h x) pow 2)`] mp_tac rint_mono_bound >>
  BETA_TAC >>
  impl_tac >- (
    rpt conj_tac
    >- (rpt gen_tac >> MATCH_MP_TAC REAL_LE_MUL >> rewrite_tac[REAL_LE_POW2] >>
        MATCH_MP_TAC REAL_LT_IMP_LE >> rewrite_tac[EXP_POS_LT])
    >- (rpt gen_tac >> MATCH_MP_TAC REAL_LE_LMUL_IMP >>
        rewrite_tac[REAL_LE_POW2, EXP_MONO_LE, REAL_LE_NEG] >>
        MATCH_MP_TAC REAL_LE_RMUL_IMP >> rewrite_tac[ABS_POS] >>
        MATCH_MP_TAC REAL_LE_LMUL_IMP >> conj_tac
        >- (MATCH_MP_TAC REAL_LE_MUL >> conj_tac >- REAL_ARITH_TAC >>
            MATCH_MP_TAC REAL_LT_IMP_LE >> rewrite_tac[PI_POS]) >>
        MATCH_MP_TAC REAL_LE_INV2 >>
        rewrite_tac[REAL_LT, REAL_LE, prim_recTheory.LESS_0] >>
        numLib.DECIDE_TAC)
    >- (gen_tac >> qspecl_then [`h`, `inv (&SUC n)`] mp_tac plancherel_reg >>
        ASM_REWRITE_TAC[] >> strip_tac)
    >- (gen_tac >> MATCH_MP_TAC exp_decay_lim >>
        rewrite_tac[REAL_LE_POW2, ABS_POS]) >>
    gen_tac >> qspecl_then [`h`, `inv (&SUC n)`] mp_tac plancherel_reg >>
    ASM_REWRITE_TAC[] >> strip_tac) >>
  strip_tac >> ASM_REWRITE_TAC[cL2_def] >> conj_tac
  >- (MATCH_MP_TAC cborel_fourier >> ASM_REWRITE_TAC[]) >>
  fs[rintegrable_def]
QED
(* fourier_inv as conj o fourier o conj.                                      *)
Theorem fourier_inv_conj:
  !g x. cintegrable g ==>
        fourier_inv g x = conj (fourier (\xi. conj (g xi)) x)
Proof
  rpt strip_tac >>
  `cintegrable (\xi. conj (g xi))`
    by (qspec_then `g` mp_tac cint_conj >> ASM_REWRITE_TAC[] >> strip_tac) >>
  rewrite_tac[fourier_alt, fourier_inv_alt] >>
  qspecl_then [`\xi. conj (g xi)`, `-(2 * pi) * x`] mp_tac cintegrable_exp_lin >>
  ASM_REWRITE_TAC[] >> disch_then (mp_tac o MATCH_MP cint_conj) >>
  BETA_TAC >> disch_then (SUBST1_TAC o SYM o CONJUNCT2) >>
  AP_TERM_TAC >> rewrite_tac[FUN_EQ_THM] >> qx_gen_tac `xi` >> BETA_TAC >>
  rewrite_tac[CONJ_MUL, conj_exp_i, CONJ_CONJ] >>
  `(-(-(2 * pi) * x * xi) : real) = 2 * pi * x * xi` by REAL_ARITH_TAC >>
  ASM_REWRITE_TAC[]
QED

(* The Plancherel inequality for fourier_inv on L^1 cap L^2.                 *)
Theorem plancherel_inv_le:
  !g. cintegrable g /\ cL2 g ==>
      cL2 (fourier_inv g) /\
      rint (\x. modu (fourier_inv g x) pow 2) <= rint (\xi. modu (g xi) pow 2)
Proof
  gen_tac >> strip_tac >>
  `cintegrable (\xi. conj (g xi))`
    by (qspec_then `g` mp_tac cint_conj >> ASM_REWRITE_TAC[] >> strip_tac) >>
  `cL2 (\xi. conj (g xi))`
    by (qpat_x_assum `cintegrable (\xi. conj (g xi))` mp_tac >>
        qpat_x_assum `cL2 g` mp_tac >>
        rewrite_tac[cL2_def, cintegrable_def] >> BETA_TAC >>
        rewrite_tac[MODU_CONJ] >> rpt strip_tac >> ASM_REWRITE_TAC[]) >>
  qspec_then `\xi. conj (g xi)` mp_tac plancherel_le >> ASM_REWRITE_TAC[] >>
  BETA_TAC >> rewrite_tac[MODU_CONJ] >> strip_tac >>
  `!x. modu (fourier_inv g x) = modu (fourier (\xi. conj (g xi)) x)`
    by (gen_tac >> qspecl_then [`g`, `x`] mp_tac fourier_inv_conj >>
        ASM_REWRITE_TAC[] >> disch_then SUBST1_TAC >> rewrite_tac[MODU_CONJ]) >>
  ASM_REWRITE_TAC[cL2_def] >> conj_tac
  >- (MATCH_MP_TAC cborel_fourier_inv >> ASM_REWRITE_TAC[]) >>
  qpat_x_assum `cL2 (fourier (\xi. conj (g xi)))` mp_tac >>
  rewrite_tac[cL2_def] >> strip_tac
QED

Theorem mul_le_sq_add[local]:
  !a b:real. 0 <= a /\ 0 <= b ==> a * b <= a pow 2 + b pow 2
Proof
  rpt strip_tac >>
  `0 <= a * b` by (MATCH_MP_TAC REAL_LE_MUL >> ASM_REWRITE_TAC[]) >>
  qspec_then `a - b` mp_tac REAL_LE_POW2 >> pop_assum mp_tac >>
  REAL_ARITH_TAC
QED

(* u conj v is integrable for u, v in L^2: |u v| <= |u|^2 + |v|^2.           *)
Theorem cL2_mul_conj:
  !u v. cL2 u /\ cL2 v ==> cintegrable (\x. u x * conj (v x))
Proof
  rpt strip_tac >>
  `rintegrable (\x. modu (u x) pow 2) /\ rintegrable (\x. modu (v x) pow 2)`
    by fs[cL2_def, rintegrable_def] >>
  `cmeasurable borel u /\ cmeasurable borel v`
    by fs[cL2_def, cborel_cmeasurable] >>
  MATCH_MP_TAC cintegrable_bound >>
  qexists_tac `\x. modu (u x) pow 2 + modu (v x) pow 2` >> rpt conj_tac
  >- (rewrite_tac[cborel_cmeasurable] >>
      qspecl_then [`borel`, `u`, `\x. conj (v x)`] mp_tac cmeasurable_mul >>
      BETA_TAC >> disch_then MATCH_MP_TAC >>
      ASM_REWRITE_TAC[sigma_algebra_borel] >>
      HO_MATCH_MP_TAC cmeasurable_conj >> ASM_REWRITE_TAC[sigma_algebra_borel])
  >- (qspecl_then [`\x. modu (u x) pow 2`, `\x. modu (v x) pow 2`] mp_tac
        rint_add >>
      BETA_TAC >> ASM_REWRITE_TAC[] >> strip_tac) >>
  BETA_TAC >> gen_tac >> rewrite_tac[MODU_MUL, MODU_CONJ] >>
  MATCH_MP_TAC mul_le_sq_add >> rewrite_tac[MODU_POS]
QED

(* |u - v|^2 = |u|^2 + |v|^2 - 2 RE (u conj v), integrated over R.           *)
Theorem l2_sub_expand:
  !u v. cL2 u /\ cL2 v ==>
        rintegrable (\x. modu (u x - v x) pow 2) /\
        rint (\x. modu (u x - v x) pow 2) =
        rint (\x. modu (u x) pow 2) + rint (\x. modu (v x) pow 2) -
        2 * RE (cint (\x. u x * conj (v x)))
Proof
  rpt gen_tac >> strip_tac >>
  `rintegrable (\x. modu (u x) pow 2) /\ rintegrable (\x. modu (v x) pow 2)`
    by fs[cL2_def, rintegrable_def] >>
  `cintegrable (\x. u x * conj (v x))`
    by (MATCH_MP_TAC cL2_mul_conj >> ASM_REWRITE_TAC[]) >>
  `rintegrable (\x. RE (u x * conj (v x)))` by fs[cintegrable_iff] >>
  `!x. modu (u x - v x) pow 2 =
       (modu (u x) pow 2 + modu (v x) pow 2) - 2 * RE (u x * conj (v x))`
    by (gen_tac >>
        rewrite_tac[MODU_POW2, RE_SUB, IM_SUB, RE_MUL, RE_CONJ, IM_CONJ] >>
        REAL_ARITH_TAC) >>
  ASM_REWRITE_TAC[RE_CINT] >>
  qspecl_then [`\x. modu (u x) pow 2`, `\x. modu (v x) pow 2`] mp_tac
    rint_add >>
  BETA_TAC >> ASM_REWRITE_TAC[] >> strip_tac >>
  qspecl_then [`\x. RE (u x * conj (v x))`, `2`] mp_tac rint_cmul >>
  BETA_TAC >> ASM_REWRITE_TAC[] >> strip_tac >>
  qspecl_then [`\x. modu (u x) pow 2 + modu (v x) pow 2`,
               `\x. 2 * RE (u x * conj (v x))`] mp_tac rint_sub >>
  BETA_TAC >> ASM_REWRITE_TAC[] >> strip_tac >> ASM_REWRITE_TAC[]
QED

Theorem cL2_sub:
  !u v. cL2 u /\ cL2 v ==> cL2 (\x. u x - v x)
Proof
  rpt strip_tac >>
  qspecl_then [`u`, `v`] mp_tac l2_sub_expand >> ASM_REWRITE_TAC[] >>
  strip_tac >> rewrite_tac[cL2_def] >> BETA_TAC >> conj_tac
  >- (rewrite_tac[cborel_cmeasurable] >> HO_MATCH_MP_TAC cmeasurable_sub >>
      fs[cL2_def, cborel_cmeasurable, sigma_algebra_borel]) >>
  fs[rintegrable_def]
QED

(* For h, G in L^1 cap L^2 with F^-1 G = f and ||G|| <= ||f||:               *)
(* ||F h - G||^2 = ||F h||^2 + ||G||^2 - 2 Re <F h, G>                       *)
(*              <= ||h||^2 + ||f||^2 - 2 Re <h, f> = ||h - f||^2.            *)
Theorem fourier_l2_dist_le:
  !h G f. cintegrable h /\ cL2 h /\ cintegrable G /\ cL2 G /\ cL2 f /\
          (!x. fourier_inv G x = f x) /\
          rint (\xi. modu (G xi) pow 2) <= rint (\x. modu (f x) pow 2) ==>
          rintegrable (\xi. modu (fourier h xi - G xi) pow 2) /\
          rint (\xi. modu (fourier h xi - G xi) pow 2) <=
          rint (\x. modu (h x - f x) pow 2)
Proof
  rpt gen_tac >> strip_tac >>
  qspec_then `h` mp_tac plancherel_le >> ASM_REWRITE_TAC[] >> strip_tac >>
  qspecl_then [`h`, `G`] mp_tac fourier_pairing >> ASM_REWRITE_TAC[] >>
  strip_tac >>
  qspecl_then [`fourier h`, `G`] mp_tac l2_sub_expand >> ASM_REWRITE_TAC[] >>
  strip_tac >>
  qspecl_then [`h`, `f`] mp_tac l2_sub_expand >> ASM_REWRITE_TAC[] >>
  strip_tac >> ASM_REWRITE_TAC[] >>
  MATCH_MP_TAC (REAL_ARITH ``!a a' b b' c:real. a <= a' /\ b <= b' ==>
                                a + b - 2 * c <= a' + b' - 2 * c``) >>
  ASM_REWRITE_TAC[]
QED

(* The forward bridge: if F^-1 G = f, G in L^1 cap L^2, ||G|| <= ||f||,      *)
(* the transforms of the truncations of f tend to G in L^2.                  *)
Theorem l2_tendsto_fourier_trunc:
  !G f. cintegrable G /\ cL2 G /\ cL2 f /\ (!x. fourier_inv G x = f x) /\
        rint (\xi. modu (G xi) pow 2) <= rint (\x. modu (f x) pow 2) ==>
        l2_tendsto (\n. fourier (trunc n f)) G
Proof
  rpt gen_tac >> strip_tac >>
  qspec_then `f` mp_tac l2_tendsto_trunc >> ASM_REWRITE_TAC[l2_tendsto_def] >>
  BETA_TAC >> strip_tac >> rpt strip_tac >>
  first_x_assum (qspec_then `e` mp_tac) >> ASM_REWRITE_TAC[] >>
  disch_then (qx_choose_then `N` assume_tac) >>
  qexists_tac `N` >> rpt strip_tac >>
  `cintegrable (trunc n f) /\ cL2 (trunc n f)`
    by (conj_tac >| [MATCH_MP_TAC cintegrable_trunc, MATCH_MP_TAC cL2_trunc] >>
        ASM_REWRITE_TAC[]) >>
  qspecl_then [`trunc n f`, `G`, `f`] mp_tac fourier_l2_dist_le >>
  ASM_REWRITE_TAC[] >> strip_tac >>
  `rintegrable (\x. modu (trunc n f x - f x) pow 2)`
    by (qspecl_then [`trunc n f`, `f`] mp_tac l2_sub_expand >>
        ASM_REWRITE_TAC[] >> strip_tac) >>
  `pos_fn_integral lborel
     (\xi. Normal (modu (fourier (trunc n f) xi - G xi) pow 2)) =
   Normal (rint (\xi. modu (fourier (trunc n f) xi - G xi) pow 2))`
    by (qspec_then `\xi. modu (fourier (trunc n f) xi - G xi) pow 2` mp_tac
          rint_pos_fn >>
        ASM_REWRITE_TAC[o_DEF] >> BETA_TAC >> disch_then MATCH_MP_TAC >>
        rewrite_tac[REAL_LE_POW2]) >>
  `pos_fn_integral lborel (\x. Normal (modu (trunc n f x - f x) pow 2)) =
   Normal (rint (\x. modu (trunc n f x - f x) pow 2))`
    by (qspec_then `\x. modu (trunc n f x - f x) pow 2` mp_tac rint_pos_fn >>
        ASM_REWRITE_TAC[o_DEF] >> BETA_TAC >> disch_then MATCH_MP_TAC >>
        rewrite_tac[REAL_LE_POW2]) >>
  MATCH_MP_TAC let_trans >>
  qexists_tac `pos_fn_integral lborel
                 (\x. Normal (modu (trunc n f x - f x) pow 2))` >>
  conj_tac >- ASM_REWRITE_TAC[extreal_le_eq] >>
  qpat_x_assum `!n. N <= n ==> _` MATCH_MP_TAC >> ASM_REWRITE_TAC[]
QED

Theorem fourier_inv_sub:
  !g1 g2 x. cintegrable g1 /\ cintegrable g2 ==>
            fourier_inv (\xi. g1 xi - g2 xi) x =
            fourier_inv g1 x - fourier_inv g2 x
Proof
  rpt strip_tac >> rewrite_tac[fourier_inv_alt] >> BETA_TAC >>
  qspecl_then [`g1`, `2 * pi * x`] mp_tac cintegrable_exp_lin >>
  qspecl_then [`g2`, `2 * pi * x`] mp_tac cintegrable_exp_lin >>
  ASM_REWRITE_TAC[] >> rpt strip_tac >>
  qspecl_then [`\xi. exp (i * complex_of_real (2 * pi * x * xi)) * g1 xi`,
               `\xi. exp (i * complex_of_real (2 * pi * x * xi)) * g2 xi`]
    mp_tac cint_sub >>
  BETA_TAC >> ASM_REWRITE_TAC[] >> strip_tac >>
  pop_assum (SUBST1_TAC o SYM) >> AP_TERM_TAC >>
  rewrite_tac[FUN_EQ_THM] >> BETA_TAC >> rewrite_tac[COMPLEX_SUB_LDISTRIB]
QED

(* The inverse bridge: for k in L^1 cap L^2 the inverse transforms of the    *)
(* truncations tend to fourier_inv k in L^2 (plancherel_inv_le on            *)
(* trunc n k - k).                                                           *)
Theorem l2_tendsto_fourier_inv_trunc:
  !k. cintegrable k /\ cL2 k ==>
      l2_tendsto (\n. fourier_inv (trunc n k)) (fourier_inv k)
Proof
  rpt strip_tac >>
  qspec_then `k` mp_tac l2_tendsto_trunc >> ASM_REWRITE_TAC[l2_tendsto_def] >>
  BETA_TAC >> strip_tac >> rpt strip_tac >>
  first_x_assum (qspec_then `e` mp_tac) >> ASM_REWRITE_TAC[] >>
  disch_then (qx_choose_then `N` assume_tac) >>
  qexists_tac `N` >> rpt strip_tac >>
  `cintegrable (trunc n k) /\ cL2 (trunc n k)`
    by (conj_tac >| [MATCH_MP_TAC cintegrable_trunc, MATCH_MP_TAC cL2_trunc] >>
        ASM_REWRITE_TAC[]) >>
  `cintegrable (\xi. trunc n k xi - k xi)`
    by (qspecl_then [`trunc n k`, `k`] mp_tac cint_sub >> ASM_REWRITE_TAC[] >>
        strip_tac) >>
  `cL2 (\xi. trunc n k xi - k xi)`
    by (MATCH_MP_TAC cL2_sub >> ASM_REWRITE_TAC[]) >>
  qspec_then `\xi. trunc n k xi - k xi` mp_tac plancherel_inv_le >>
  ASM_REWRITE_TAC[] >> BETA_TAC >> strip_tac >>
  `!x. fourier_inv (trunc n k) x - fourier_inv k x =
       fourier_inv (\xi. trunc n k xi - k xi) x`
    by (gen_tac >> CONV_TAC SYM_CONV >> MATCH_MP_TAC fourier_inv_sub >>
        ASM_REWRITE_TAC[]) >>
  ASM_REWRITE_TAC[] >>
  `rintegrable
     (\x. modu (fourier_inv (\xi. trunc n k xi - k xi) x) pow 2)`
    by fs[cL2_def, rintegrable_def] >>
  `pos_fn_integral lborel
     (\x. Normal (modu (fourier_inv (\xi. trunc n k xi - k xi) x) pow 2)) =
   Normal (rint (\x. modu (fourier_inv (\xi. trunc n k xi - k xi) x) pow 2))`
    by (qspec_then `\x. modu (fourier_inv (\xi. trunc n k xi - k xi) x) pow 2`
          mp_tac rint_pos_fn >>
        ASM_REWRITE_TAC[o_DEF] >> BETA_TAC >> disch_then MATCH_MP_TAC >>
        rewrite_tac[REAL_LE_POW2]) >>
  `rintegrable (\x. modu (trunc n k x - k x) pow 2)`
    by (qspecl_then [`trunc n k`, `k`] mp_tac l2_sub_expand >>
        ASM_REWRITE_TAC[] >> strip_tac) >>
  `pos_fn_integral lborel (\x. Normal (modu (trunc n k x - k x) pow 2)) =
   Normal (rint (\x. modu (trunc n k x - k x) pow 2))`
    by (qspec_then `\x. modu (trunc n k x - k x) pow 2` mp_tac rint_pos_fn >>
        ASM_REWRITE_TAC[o_DEF] >> BETA_TAC >> disch_then MATCH_MP_TAC >>
        rewrite_tac[REAL_LE_POW2]) >>
  MATCH_MP_TAC let_trans >>
  qexists_tac `pos_fn_integral lborel
                 (\x. Normal (modu (trunc n k x - k x) pow 2))` >>
  conj_tac >- ASM_REWRITE_TAC[extreal_le_eq] >>
  qpat_x_assum `!n. N <= n ==> _` MATCH_MP_TAC >> ASM_REWRITE_TAC[]
QED

(* fourier_inv_L2 depends only on the a.e. class of its argument.            *)
Theorem fourier_inv_L2_cong_AE:
  !g1 g2. (AE x::lborel. g1 x = g2 x) ==>
          fourier_inv_L2 g1 = fourier_inv_L2 g2
Proof
  rpt strip_tac >>
  `!n. fourier_inv (trunc n g1) = fourier_inv (trunc n g2)`
    by (gen_tac >> rewrite_tac[FUN_EQ_THM, fourier_inv_def] >> gen_tac >>
        MATCH_MP_TAC cint_cong_AE >> BETA_TAC >>
        HO_MATCH_MP_TAC AE_subset >> qexists_tac `\x. g1 x = g2 x` >>
        BETA_TAC >> ASM_REWRITE_TAC[trunc_def] >> rpt strip_tac >>
        ASM_REWRITE_TAC[]) >>
  ASM_REWRITE_TAC[fourier_inv_L2_def]
QED

(* A Borel k with |k| <= |G| a.e. for some G in L^2 is in L^2.               *)
Theorem cL2_ae_le:
  !k G. cborel k /\ cL2 G /\ (AE x::lborel. modu (k x) <= modu (G x)) ==>
        cL2 k
Proof
  rpt strip_tac >>
  `rintegrable (\x. modu (G x) pow 2)` by fs[cL2_def, rintegrable_def] >>
  `(\x. modu (k x) pow 2) IN borel_measurable borel`
    by (MATCH_MP_TAC cborel_modu_sq >> ASM_REWRITE_TAC[]) >>
  `pos_fn_integral lborel (\x. Normal (modu (G x) pow 2)) =
   Normal (rint (\x. modu (G x) pow 2))`
    by (qspec_then `\x. modu (G x) pow 2` mp_tac rint_pos_fn >>
        ASM_REWRITE_TAC[o_DEF] >> BETA_TAC >> disch_then MATCH_MP_TAC >>
        rewrite_tac[REAL_LE_POW2]) >>
  `pos_fn_integral lborel (\x. Normal (modu (k x) pow 2)) <=
   pos_fn_integral lborel (\x. Normal (modu (G x) pow 2))`
    by (MATCH_MP_TAC pos_fn_integral_mono_AE >> BETA_TAC >>
        rewrite_tac[measure_space_lborel, extreal_of_num_def, extreal_le_eq,
                    REAL_LE_POW2] >>
        HO_MATCH_MP_TAC AE_subset >>
        qexists_tac `\x. modu (k x) <= modu (G x)` >> BETA_TAC >>
        ASM_REWRITE_TAC[] >> rpt strip_tac >> MATCH_MP_TAC POW_LE >>
        ASM_REWRITE_TAC[MODU_POS]) >>
  `rintegrable (\x. modu (k x) pow 2)`
    by (MATCH_MP_TAC rintegrable_pos >> rewrite_tac[o_DEF] >> BETA_TAC >>
        ASM_REWRITE_TAC[REAL_LE_POW2, lt_infty] >>
        MATCH_MP_TAC let_trans >>
        qexists_tac `pos_fn_integral lborel (\x. Normal (modu (G x) pow 2))` >>
        ASM_REWRITE_TAC[lt_infty]) >>
  fs[cL2_def, rintegrable_def]
QED

(* The bridge: if F^-1 G = P and F^-1 K = Q with G, K in L^1 cap L^2,        *)
(* ||G|| <= ||P|| and K = -i sgn G a.e., then (P, Q) is a Hilbert pair: by   *)
(* l2_tendsto_fourier_trunc fourier_L2 P = G a.e., so the multiplier of      *)
(* fourier_L2 P is K a.e., and fourier_inv_L2 K = F^-1 K = Q a.e.            *)
Theorem pair_of_fourier:
  !P Q G K. cintegrable G /\ cL2 G /\
            (!x. fourier_inv G x = complex_of_real (P x)) /\
            rint (\xi. modu (G xi) pow 2) <= rint (\x. P x pow 2) /\
            cintegrable K /\
            (AE xi::lborel. K xi = hilbert_symbol xi * G xi) /\
            (!x. fourier_inv K x = complex_of_real (Q x)) ==>
            is_hilbert_pair P Q
Proof
  qx_genl_tac [`P`, `Q`, `G`, `k`] >> strip_tac >>
  `cL2 (\x. complex_of_real (P x))`
    by (qspec_then `G` mp_tac plancherel_inv_le >> ASM_REWRITE_TAC[] >>
        strip_tac >>
        `fourier_inv G = (\x. complex_of_real (P x))`
          by (rewrite_tac[FUN_EQ_THM] >> BETA_TAC >> ASM_REWRITE_TAC[]) >>
        pop_assum (SUBST1_TAC o SYM) >> ASM_REWRITE_TAC[]) >>
  `!x. modu (complex_of_real (P x)) pow 2 = P x pow 2`
    by rewrite_tac[MODU_REAL, REAL_POW2_ABS] >>
  `l2_tendsto (\n. fourier (trunc n (\x. complex_of_real (P x)))) G`
    by (MATCH_MP_TAC l2_tendsto_fourier_trunc >> BETA_TAC >>
        ASM_REWRITE_TAC[]) >>
  `!n. cborel (fourier (trunc n (\x. complex_of_real (P x))))`
    by (gen_tac >> MATCH_MP_TAC cborel_fourier >>
        MATCH_MP_TAC cintegrable_trunc >> ASM_REWRITE_TAC[]) >>
  qspecl_then [`\x. complex_of_real (P x)`, `G`] mp_tac fourier_L2_ae >>
  ASM_REWRITE_TAC[] >> strip_tac >>
  `AE x::lborel.
     hilbert_multiplier (fourier_L2 (\x. complex_of_real (P x))) x = k x`
    by (HO_MATCH_MP_TAC AE_subset >>
        qexists_tac `\x. fourier_L2 (\x. complex_of_real (P x)) x = G x /\
                         k x = hilbert_symbol x * G x` >>
        BETA_TAC >> conj_tac
        >- (HO_MATCH_MP_TAC AE_INTER >>
            ASM_REWRITE_TAC[measure_space_lborel]) >>
        rpt strip_tac >> ASM_REWRITE_TAC[hilbert_multiplier_def]) >>
  `cL2 k`
    by (MATCH_MP_TAC cL2_ae_le >> qexists_tac `G` >> ASM_REWRITE_TAC[] >>
        conj_tac >- fs[cintegrable_def] >>
        HO_MATCH_MP_TAC AE_subset >>
        qexists_tac `\x. k x = hilbert_symbol x * G x` >> BETA_TAC >>
        ASM_REWRITE_TAC[] >> rpt strip_tac >> ASM_REWRITE_TAC[MODU_MUL] >>
        qspecl_then [`modu (G x)`, `modu (hilbert_symbol x)`, `1`] mp_tac
          REAL_LE_RMUL_IMP >>
        rewrite_tac[norm_hilbert_symbol_le_one, MODU_POS, REAL_MUL_LID]) >>
  qspec_then `k` mp_tac l2_tendsto_fourier_inv_trunc >> ASM_REWRITE_TAC[] >>
  strip_tac >>
  `!n. cborel (fourier_inv (trunc n k))`
    by (gen_tac >> MATCH_MP_TAC cborel_fourier_inv >>
        MATCH_MP_TAC cintegrable_trunc >> ASM_REWRITE_TAC[]) >>
  `cL2 (fourier_inv k)`
    by (qspec_then `k` mp_tac plancherel_inv_le >> ASM_REWRITE_TAC[] >>
        strip_tac) >>
  qspecl_then [`k`, `fourier_inv k`] mp_tac fourier_inv_L2_ae >>
  ASM_REWRITE_TAC[] >> strip_tac >>
  `fourier_inv_L2
     (hilbert_multiplier (fourier_L2 (\x. complex_of_real (P x)))) =
   fourier_inv_L2 k`
    by (MATCH_MP_TAC fourier_inv_L2_cong_AE >> ASM_REWRITE_TAC[]) >>
  rewrite_tac[is_hilbert_pair_def] >>
  qexists_tac `\x. complex_of_real (P x)` >> BETA_TAC >>
  ASM_REWRITE_TAC[hilbert_transform_def, MATCH_MP AE_T measure_space_lborel] >>
  HO_MATCH_MP_TAC AE_subset >>
  qexists_tac `\x. fourier_inv_L2 k x = complex_of_real (Q x)` >> BETA_TAC >>
  ASM_REWRITE_TAC[] >> rpt strip_tac >> ASM_REWRITE_TAC[]
QED

val _ = export_theory();

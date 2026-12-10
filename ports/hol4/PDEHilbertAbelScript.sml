(* ========================================================================= *)
(* The Abel-damped Hilbert symbol hilbert_symbol xi * exp (-(2 pi e |xi|))   *)
(* and its inverse Fourier transform, the conjugate Poisson kernel           *)
(* inv pi * (t / (e^2 + t^2)); the inverse transform of exp (-(2 pi e |xi|)) *)
(* (the Poisson kernel); and fourier_inv g = fourier_inv_L2 G a.e. for g in  *)
(* L^1 a.e. equal to G in L^2 (PDE.Analysis.hilbertAbelSymbol,               *)
(* hilbertAbelKernel, integrable_hilbertAbelWeight,                          *)
(* integrable_hilbertAbelSymbol, hilbertAbelInverseIntegrand_pos/neg,        *)
(* hilbertAbel_halfLine_sum, fourierInv_hilbertAbelSymbol,                   *)
(* fourierInv_exp_neg_abs, fourierInv_eq_L2_ae). The inverse transforms are  *)
(* the phase integrals cint_symbol_exp_abs / cint_exp_abs_real               *)
(* (PDEPoissonPairTheory) with k = 1, a = 2 pi e, c = 2 pi t.                *)
(* ========================================================================= *)

open HolKernel Parse boolLib bossLib;
open realTheory realLib transcTheory complexTheory pred_setTheory
     extrealTheory measureTheory borelTheory real_borelTheory lebesgueTheory
     martingaleTheory lebesgue_measureTheory sigma_algebraTheory
     PDEFourierL2Theory PDEComplexIntTheory PDEImproperTheory
     PDEPlancherelTheory PDEL2UniqueTheory PDEPoissonPairTheory;

val _ = new_theory "PDEHilbertAbel";

(* RE / IM normal form of complex products of i, real casts and pairs.       *)
val cplx_tac =
  rewrite_tac[COMPLEX_RE_IM_EQ, RE_ADD, IM_ADD, RE_MUL, IM_MUL, RE_NEG,
              IM_NEG, RE_I, IM_I, RE_COMPLEX_OF_REAL, IM_COMPLEX_OF_REAL,
              RE_PAIR, IM_PAIR, RE_EXP_I, IM_EXP_I] >>
  REAL_ARITH_TAC;

val field_tac =
  rpt (qpat_x_assum `_ <> (0:real)` mp_tac) >> rpt (pop_assum kall_tac) >>
  RealField.REAL_FIELD_TAC;

Theorem den_nz[local]:
  !(a:real) (c:real). 0 < a ==> a pow 2 + c pow 2 <> 0
Proof
  rpt gen_tac >> strip_tac >>
  `0 < a pow 2` by (MATCH_MP_TAC REAL_POW_LT >> ASM_REWRITE_TAC[]) >>
  `0 <= c pow 2` by rewrite_tac[REAL_LE_POW2] >>
  rpt (pop_assum mp_tac) >> REAL_ARITH_TAC
QED

Theorem pi_facts[local]:
  !(e:real). 0 < e ==> pi <> 0 /\ 0 < 2 * pi * e
Proof
  gen_tac >> strip_tac >> assume_tac PI_POS >> conj_tac >|
  [qpat_x_assum `0 < pi` mp_tac >> REAL_ARITH_TAC,
   MATCH_MP_TAC REAL_LT_MUL >> ASM_REWRITE_TAC[] >>
   qpat_x_assum `0 < pi` mp_tac >> REAL_ARITH_TAC]
QED

Theorem cexp_real[local]:
  !(r:real). exp (complex_of_real r) = complex_of_real (exp r)
Proof
  gen_tac >>
  rewrite_tac[complex_exp, RE_COMPLEX_OF_REAL, IM_COMPLEX_OF_REAL, COS_0,
              SIN_0, COMPLEX_RE_IM_EQ, RE_SCALAR, IM_SCALAR, RE_PAIR,
              IM_PAIR] >>
  REAL_ARITH_TAC
QED

(* PDE.Analysis.hilbertAbelSymbol: the Abel-damped Hilbert symbol.           *)
Definition hilbert_abel_symbol_def:
  hilbert_abel_symbol (e : real) (xi : real) : complex =
    hilbert_symbol xi * complex_of_real (exp (-(2 * pi * e) * abs xi))
End

(* PDE.Analysis.hilbertAbelKernel: the conjugate Poisson kernel.             *)
Definition hilbert_abel_kernel_def:
  hilbert_abel_kernel (e : real) (t : real) : real =
    inv pi * (t / (e pow 2 + t pow 2))
End

Theorem hilbert_abel_symbol_eta[local]:
  !(e:real). hilbert_abel_symbol e =
    (\xi:real. hilbert_symbol xi *
               complex_of_real (1 * exp (-(2 * pi * e * abs xi))))
Proof
  gen_tac >> rewrite_tac[FUN_EQ_THM] >> BETA_TAC >>
  rewrite_tac[hilbert_abel_symbol_def, REAL_MUL_LID, REAL_MUL_LNEG]
QED

(* PDE.Analysis.integrable_hilbertAbelWeight.                                *)
Theorem integrable_hilbert_abel_weight:
  !(a:real). 0 < a ==> lintegrable (\xi:real. exp (-a * abs xi))
Proof
  rpt strip_tac >>
  qspecl_then [`1`, `a`, `0`] mp_tac cint_exp_abs_real >> ASM_REWRITE_TAC[] >>
  rewrite_tac[cintegrable_iff] >> BETA_TAC >>
  rewrite_tac[RE_COMPLEX_OF_REAL, REAL_MUL_LID] >> strip_tac >>
  rewrite_tac[lintegrable_def, REAL_MUL_LNEG] >>
  qexists_tac `\xi:real. exp (-(a * abs xi))` >> BETA_TAC >>
  ASM_REWRITE_TAC[MATCH_MP AE_T measure_space_lborel]
QED

(* PDE.Analysis.integrable_hilbertAbelSymbol.                                *)
Theorem integrable_hilbert_abel_symbol:
  !(e:real). 0 < e ==> cintegrable (hilbert_abel_symbol e)
Proof
  rpt strip_tac >>
  qspec_then `e` mp_tac pi_facts >> ASM_REWRITE_TAC[] >> strip_tac >>
  rewrite_tac[hilbert_abel_symbol_eta] >>
  qspecl_then [`1`, `2 * pi * e`, `0`] mp_tac cint_symbol_exp_abs >>
  ASM_REWRITE_TAC[] >> strip_tac
QED

(* PDE.Analysis.hilbertAbelInverseIntegrand_pos.                             *)
Theorem hilbert_abel_inverse_integrand_pos:
  !(e:real) (t:real) (xi:real). 0 < xi ==>
    exp (complex_of_real (2 * pi * (xi * t)) * i) * hilbert_abel_symbol e xi =
    -i * exp ((-complex_of_real (2 * pi * e) +
               complex_of_real (2 * pi * t) * i) * complex_of_real xi)
Proof
  rpt gen_tac >> strip_tac >>
  `abs xi = xi` by (qpat_x_assum `0 < xi` mp_tac >> REAL_ARITH_TAC) >>
  `hilbert_symbol xi = -i`
    by (MATCH_MP_TAC hilbert_symbol_of_pos >> first_assum ACCEPT_TAC) >>
  `complex_of_real (2 * pi * (xi * t)) * i =
   i * complex_of_real (2 * pi * t * xi)` by cplx_tac >>
  `(-complex_of_real (2 * pi * e) + complex_of_real (2 * pi * t) * i) *
   complex_of_real xi =
   complex_of_real (-(2 * pi * e) * xi) +
   i * complex_of_real (2 * pi * t * xi)`
    by cplx_tac >>
  ASM_REWRITE_TAC[hilbert_abel_symbol_def, COMPLEX_EXP_ADD, cexp_real,
                  exp_i_of_real] >>
  cplx_tac
QED

(* PDE.Analysis.hilbertAbelInverseIntegrand_neg.                             *)
Theorem hilbert_abel_inverse_integrand_neg:
  !(e:real) (t:real) (xi:real). xi < 0 ==>
    exp (complex_of_real (2 * pi * (xi * t)) * i) * hilbert_abel_symbol e xi =
    i * exp ((complex_of_real (2 * pi * e) +
              complex_of_real (2 * pi * t) * i) * complex_of_real xi)
Proof
  rpt gen_tac >> strip_tac >>
  `abs xi = -xi` by (qpat_x_assum `xi < 0` mp_tac >> REAL_ARITH_TAC) >>
  `hilbert_symbol xi = i`
    by (MATCH_MP_TAC hilbert_symbol_of_neg >> first_assum ACCEPT_TAC) >>
  `complex_of_real (2 * pi * (xi * t)) * i =
   i * complex_of_real (2 * pi * t * xi)` by cplx_tac >>
  `(complex_of_real (2 * pi * e) + complex_of_real (2 * pi * t) * i) *
   complex_of_real xi =
   complex_of_real (-(2 * pi * e) * -xi) +
   i * complex_of_real (2 * pi * t * xi)`
    by cplx_tac >>
  ASM_REWRITE_TAC[hilbert_abel_symbol_def, COMPLEX_EXP_ADD, cexp_real,
                  exp_i_of_real] >>
  cplx_tac
QED

Theorem neg_pow_two[local]:
  !(x:real). (-x) pow 2 = x pow 2
Proof
  gen_tac >> rewrite_tac[POW_2] >> REAL_ARITH_TAC
QED

(* PDE.Analysis.hilbertAbel_halfLine_sum.                                    *)
Theorem hilbert_abel_half_line_sum:
  !(a:real) (b:real).
    i / (-complex_of_real a + complex_of_real b * i) +
    i / (complex_of_real a + complex_of_real b * i) =
    complex_of_real (2 * b / (a pow 2 + b pow 2))
Proof
  rpt gen_tac >>
  `-complex_of_real a + complex_of_real b * i = (-a, b) /\
   complex_of_real a + complex_of_real b * i = (a, b)` by cplx_tac >>
  ASM_REWRITE_TAC[complex_div, complex_inv, RE_PAIR, IM_PAIR, neg_pow_two] >>
  rewrite_tac[COMPLEX_RE_IM_EQ, RE_ADD, IM_ADD, RE_MUL, IM_MUL, RE_I, IM_I,
              RE_COMPLEX_OF_REAL, IM_COMPLEX_OF_REAL, RE_PAIR, IM_PAIR,
              real_div] >>
  REAL_ARITH_TAC
QED

(* PDE.Analysis.fourierInv_hilbertAbelSymbol.                                *)
Theorem fourier_inv_hilbert_abel_symbol:
  !(e:real) (t:real). 0 < e ==>
    fourier_inv (hilbert_abel_symbol e) t =
    complex_of_real (hilbert_abel_kernel e t)
Proof
  rpt gen_tac >> strip_tac >>
  qspec_then `e` mp_tac pi_facts >> ASM_REWRITE_TAC[] >> strip_tac >>
  rewrite_tac[hilbert_abel_symbol_eta, fourier_inv_alt] >> BETA_TAC >>
  qspecl_then [`1`, `2 * pi * e`, `2 * pi * t`] mp_tac cint_symbol_exp_abs >>
  ASM_REWRITE_TAC[] >> DISCH_THEN (SUBST1_TAC o CONJUNCT2) >>
  rewrite_tac[hilbert_abel_kernel_def] >> AP_TERM_TAC >>
  qspecl_then [`2 * pi * e`, `2 * pi * t`] mp_tac den_nz >>
  ASM_REWRITE_TAC[] >> strip_tac >>
  qspecl_then [`e`, `t`] mp_tac den_nz >> ASM_REWRITE_TAC[] >> strip_tac >>
  field_tac
QED

(* PDE.Analysis.fourierInv_exp_neg_abs.                                      *)
Theorem fourier_inv_exp_neg_abs:
  !(e:real) (t:real). 0 < e ==>
    fourier_inv (\xi:real. complex_of_real (exp (-(2 * pi * e) * abs xi))) t =
    complex_of_real (inv pi * (e / (e pow 2 + t pow 2)))
Proof
  rpt gen_tac >> strip_tac >>
  qspec_then `e` mp_tac pi_facts >> ASM_REWRITE_TAC[] >> strip_tac >>
  `(\xi:real. complex_of_real (exp (-(2 * pi * e) * abs xi))) =
   (\xi:real. complex_of_real (1 * exp (-(2 * pi * e * abs xi))))`
    by (rewrite_tac[FUN_EQ_THM] >> BETA_TAC >>
        rewrite_tac[REAL_MUL_LID, REAL_MUL_LNEG]) >>
  pop_assum SUBST1_TAC >> rewrite_tac[fourier_inv_alt] >> BETA_TAC >>
  qspecl_then [`1`, `2 * pi * e`, `2 * pi * t`] mp_tac cint_exp_abs_real >>
  ASM_REWRITE_TAC[] >> DISCH_THEN (SUBST1_TAC o CONJUNCT2) >> AP_TERM_TAC >>
  qspecl_then [`2 * pi * e`, `2 * pi * t`] mp_tac den_nz >>
  ASM_REWRITE_TAC[] >> strip_tac >>
  qspecl_then [`e`, `t`] mp_tac den_nz >> ASM_REWRITE_TAC[] >> strip_tac >>
  field_tac
QED

(* For a Borel integrable g a.e. equal to G in L^2, the inverse Fourier     *)
(* integral of g is the L^2 inverse transform of G.                         *)
Theorem fourier_inv_eq_L2_ae_cintegrable:
  !(g:real -> complex) (G:real -> complex).
    cintegrable g /\ cL2 G /\ (AE x::lborel. g x = G x) ==>
    AE x::lborel. fourier_inv g x = fourier_inv_L2 G x
Proof
  rpt strip_tac >>
  `cL2 g`
    by (MATCH_MP_TAC cL2_ae_le >> qexists_tac `G` >> ASM_REWRITE_TAC[] >>
        conj_tac >- fs[cintegrable_def] >>
        HO_MATCH_MP_TAC AE_subset >> qexists_tac `\x. g x = G x` >>
        BETA_TAC >> ASM_REWRITE_TAC[] >> rpt strip_tac >>
        ASM_REWRITE_TAC[REAL_LE_REFL]) >>
  `fourier_inv_L2 G = fourier_inv_L2 g`
    by (MATCH_MP_TAC fourier_inv_L2_cong_AE >>
        HO_MATCH_MP_TAC AE_subset >> qexists_tac `\x. g x = G x` >>
        BETA_TAC >> ASM_REWRITE_TAC[] >> rpt strip_tac >>
        ASM_REWRITE_TAC[]) >>
  ASM_REWRITE_TAC[] >>
  qspec_then `g` mp_tac l2_tendsto_fourier_inv_trunc >> ASM_REWRITE_TAC[] >>
  strip_tac >>
  `!n. cborel (fourier_inv (trunc n g))`
    by (gen_tac >> MATCH_MP_TAC cborel_fourier_inv >>
        MATCH_MP_TAC cintegrable_trunc >> ASM_REWRITE_TAC[]) >>
  `cL2 (fourier_inv g)`
    by (qspec_then `g` mp_tac plancherel_inv_le >> ASM_REWRITE_TAC[] >>
        strip_tac) >>
  qspecl_then [`g`, `fourier_inv g`] mp_tac fourier_inv_L2_ae >>
  ASM_REWRITE_TAC[] >> strip_tac >>
  HO_MATCH_MP_TAC AE_subset >>
  qexists_tac `\x. fourier_inv_L2 g x = fourier_inv g x` >> BETA_TAC >>
  ASM_REWRITE_TAC[] >> rpt strip_tac >> ASM_REWRITE_TAC[]
QED

(* PDE.Analysis.fourierInv_eq_L2_ae. Mathlib's Integrable g (a.e. strongly   *)
(* measurable, finite integral of |g|) is a.e. equality to a Borel           *)
(* integrable h; fourier_inv g = fourier_inv h, since cint respects a.e.     *)
(* equality of integrands.                                                   *)
Theorem fourier_inv_eq_L2_ae:
  !(g:real -> complex) (G:real -> complex).
    (?h. cintegrable h /\ AE x::lborel. g x = h x) /\ cL2 G /\
    (AE x::lborel. g x = G x) ==>
    AE x::lborel. fourier_inv g x = fourier_inv_L2 G x
Proof
  rpt strip_tac >>
  `!x. fourier_inv g x = fourier_inv h x`
    by (gen_tac >> rewrite_tac[fourier_inv_def] >>
        MATCH_MP_TAC cint_cong_AE >> BETA_TAC >>
        HO_MATCH_MP_TAC AE_subset >> qexists_tac `\y. g y = h y` >>
        BETA_TAC >> ASM_REWRITE_TAC[] >> rpt strip_tac >>
        ASM_REWRITE_TAC[]) >>
  ASM_REWRITE_TAC[] >> MATCH_MP_TAC fourier_inv_eq_L2_ae_cintegrable >>
  ASM_REWRITE_TAC[] >>
  `measure_space lborel` by rewrite_tac[measure_space_lborel] >>
  `AE y::lborel. g y = h y /\ g y = G y`
    by (HO_MATCH_MP_TAC AE_INTER >> ASM_REWRITE_TAC[]) >>
  HO_MATCH_MP_TAC AE_subset >> qexists_tac `\y. g y = h y /\ g y = G y` >>
  BETA_TAC >> ASM_REWRITE_TAC[] >> rpt strip_tac >> metis_tac[]
QED

val _ = export_theory();

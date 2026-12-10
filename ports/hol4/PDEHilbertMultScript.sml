(* ========================================================================= *)
(* The Hilbert multiplier hilbert_multiplier f xi = hilbert_symbol xi * f xi *)
(* on L^2 representatives: it is C-linear, maps cL2 into cL2 and preserves   *)
(* the L^2 norm (|hilbert_symbol| = 1 off the null set {0}), and applied     *)
(* twice it is -1 a.e.; hilbert_transform is fourier_inv_L2 o                *)
(* hilbert_multiplier o fourier_L2 (PDE.Analysis.hilbertMultiplier_memLp,    *)
(* norm_hilbertMultiplierLinearMap, coe_hilbertMultiplier,                   *)
(* hilbertMultiplier_sq, hilbertTransform_apply).                            *)
(* ========================================================================= *)

open HolKernel Parse boolLib bossLib;
open realTheory realLib complexTheory pred_setTheory extrealTheory
     measureTheory borelTheory real_borelTheory lebesgueTheory
     martingaleTheory lebesgue_measureTheory sigma_algebraTheory
     PDEFourierL2Theory PDEComplexIntTheory PDEPlancherelTheory;

val _ = new_theory "PDEHilbertMult";

(* The singleton {0} is Lebesgue-null.                                       *)
Theorem ae_ne_zero[local]:
  AE x::lborel. x <> (0:real)
Proof
  rw[AE_ALT] >> qexists_tac `{0}` >>
  rw[null_set_def, sets_lborel, lambda_sing, borel_measurable_sets_sing,
     SUBSET_DEF]
QED

Theorem cborel_hilbert_multiplier[local]:
  !f. cborel f ==> cborel (\xi:real. hilbert_symbol xi * f xi)
Proof
  rpt strip_tac >> rewrite_tac[cborel_cmeasurable] >>
  qspecl_then [`borel`, `hilbert_symbol`, `f`] mp_tac cmeasurable_mul >>
  BETA_TAC >> disch_then MATCH_MP_TAC >>
  ASM_REWRITE_TAC[sigma_algebra_borel, GSYM cborel_cmeasurable,
                  measurable_hilbert_symbol]
QED

(* hilbertMultiplierLinearMap is C-linear, pointwise on representatives.    *)
Theorem hilbert_multiplier_linear:
  !(a:complex) (f:real -> complex) (g:real -> complex) (xi:real).
    hilbert_multiplier (\x:real. a * f x + g x) xi =
    a * hilbert_multiplier f xi + hilbert_multiplier g xi
Proof
  rpt gen_tac >> rewrite_tac[hilbert_multiplier_def] >> BETA_TAC >>
  rewrite_tac[COMPLEX_ADD_LDISTRIB, COMPLEX_MUL_ASSOC] >>
  AP_THM_TAC >> AP_TERM_TAC >> AP_THM_TAC >> AP_TERM_TAC >>
  MATCH_ACCEPT_TAC COMPLEX_MUL_COMM
QED

(* PDE.Analysis.hilbertMultiplier_memLp.                                     *)
Theorem hilbert_multiplier_mem_l2:
  !f. cL2 f ==> cL2 (\xi:real. hilbert_symbol xi * f xi)
Proof
  rpt strip_tac >> MATCH_MP_TAC cL2_ae_le >> qexists_tac `f` >>
  ASM_REWRITE_TAC[] >> conj_tac >|
  [MATCH_MP_TAC cborel_hilbert_multiplier >>
   qpat_x_assum `cL2 f` mp_tac >> rewrite_tac[cL2_def] >> strip_tac,
   HO_MATCH_MP_TAC AE_subset >> qexists_tac `\x:real. T` >> BETA_TAC >>
   rewrite_tac[MATCH_MP AE_T measure_space_lborel] >> rpt strip_tac >>
   rewrite_tac[MODU_MUL] >>
   qspecl_then [`modu (f x)`, `modu (hilbert_symbol x)`, `1`] mp_tac
     REAL_LE_RMUL_IMP >>
   rewrite_tac[REAL_MUL_LID, MODU_POS, norm_hilbert_symbol_le_one]]
QED

(* The multiplier preserves |f|^2 off the null set {0}.                      *)
Theorem modu_hilbert_multiplier_ae[local]:
  !f. AE xi::lborel.
        modu (hilbert_multiplier f xi) pow 2 = modu (f xi) pow 2
Proof
  gen_tac >> HO_MATCH_MP_TAC AE_subset >> qexists_tac `\x:real. x <> 0` >>
  BETA_TAC >> rewrite_tac[ae_ne_zero] >> rpt strip_tac >>
  rewrite_tac[hilbert_multiplier_def, MODU_MUL] >>
  first_x_assum (SUBST1_TAC o MATCH_MP norm_hilbert_symbol_of_ne_zero) >>
  rewrite_tac[REAL_MUL_LID]
QED

Theorem rint_hilbert_multiplier_sq:
  !f. cL2 f ==>
      rint (\xi:real. modu (hilbert_multiplier f xi) pow 2) =
      rint (\xi:real. modu (f xi) pow 2)
Proof
  rpt strip_tac >> MATCH_MP_TAC rint_cong_AE >> BETA_TAC >>
  rewrite_tac[modu_hilbert_multiplier_ae]
QED

(* PDE.Analysis.norm_hilbertMultiplierLinearMap: the L^2 norm.              *)
Theorem norm_hilbert_multiplier:
  !f. cL2 f ==>
      sqrt (rint (\xi:real. modu (hilbert_multiplier f xi) pow 2)) =
      sqrt (rint (\xi:real. modu (f xi) pow 2))
Proof
  rpt strip_tac >> AP_TERM_TAC >> MATCH_MP_TAC rint_hilbert_multiplier_sq >>
  first_assum ACCEPT_TAC
QED

(* PDE.Analysis.coe_hilbertMultiplier.                                       *)
Theorem coe_hilbert_multiplier:
  !f. cL2 f ==>
      AE xi::lborel. hilbert_multiplier f xi = hilbert_symbol xi * f xi
Proof
  rpt strip_tac >> rewrite_tac[hilbert_multiplier_def] >>
  MATCH_ACCEPT_TAC (MATCH_MP AE_T measure_space_lborel)
QED

(* PDE.Analysis.hilbertMultiplier_sq.                                        *)
Theorem hilbert_multiplier_sq:
  !f. cL2 f ==>
      AE xi::lborel. hilbert_multiplier (hilbert_multiplier f) xi = -f xi
Proof
  rpt strip_tac >> HO_MATCH_MP_TAC AE_subset >>
  qexists_tac `\x:real. x <> 0` >> BETA_TAC >> rewrite_tac[ae_ne_zero] >>
  rpt strip_tac >>
  rewrite_tac[hilbert_multiplier_def, COMPLEX_MUL_ASSOC] >>
  first_x_assum (SUBST1_TAC o MATCH_MP hilbert_symbol_sq_of_ne_zero) >>
  rewrite_tac[COMPLEX_MUL_LNEG, COMPLEX_MUL_LID]
QED

(* PDE.Analysis.hilbertTransform_apply.                                      *)
Theorem hilbert_transform_apply:
  !f. hilbert_transform f =
      fourier_inv_L2 (hilbert_multiplier (fourier_L2 f))
Proof
  rewrite_tac[hilbert_transform_def]
QED

val _ = export_theory();

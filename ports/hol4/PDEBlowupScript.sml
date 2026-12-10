(* ========================================================================= *)
(* The blowup theorems of levels 3 and 3.5 of BlowupZoo (Stretching.blowup   *)
(* and GeneralizedCLM.blowup), assembled from the clauses proved in          *)
(* PDEStretchingScript.sml, PDEGeneralizedCLMScript.sml and                  *)
(* PDEPrincipalValueScript.sml. The Biot-Savart parts need the Poisson       *)
(* Hilbert pairs: each *_of_pair theorem is an implication from the pair     *)
(* family it uses (the hypothesis is the statement of that family), and      *)
(* the final theorems at the end apply it to the families proved in          *)
(* PDEPoissonPairScript.sml.                                                 *)
(* Lean's `have T := e; P T` is HOL4's `let Tb = e in P Tb` (T and F are     *)
(* the HOL4 constants for truth and falsity).                                *)
(* ========================================================================= *)

open HolKernel Parse boolLib bossLib;
open realTheory realLib transcTheory limTheory pred_setTheory
     PDECalculusTheory PDEFourierL2Theory PDENonlinearHeatTheory
     PDEDeGregorioTheory PDEStretchingTheory PDEGeneralizedCLMTheory
     PDEImproperTheory PDEPrincipalValueTheory;

val _ = new_theory "PDEBlowup";

Theorem in_ico[local]:
  !t a b : real. t IN {t | a <= t /\ t < b} <=> a <= t /\ t < b
Proof
  rw[]
QED

Theorem in_iio[local]:
  !t a : real. t IN {t | t < a} <=> t < a
Proof
  rw[]
QED

(* ------------------------------------------------------------------------- *)
(* Level 3: Stretching                                                       *)
(* ------------------------------------------------------------------------- *)

(* Stretching.isHilbertPair, from the level 3 Poisson pair family.           *)
Theorem stretching_biot_savart_of_pair:
  (!A b. 0 < b ==>
     is_hilbert_pair (\x. -(A * x) / (x pow 2 + b pow 2))
                     (\x. A * b / (x pow 2 + b pow 2))) ==>
  !A c t. 0 < stretching_height A c t ==>
    is_hilbert_pair (\x. stretching_vorticity A c x t)
                    (lderiv (\x. stretching_velocity A c x t))
Proof
  rpt strip_tac >>
  `(\x. stretching_vorticity A c x t) =
   (\x. -(A * x) / (x pow 2 + stretching_height A c t pow 2))`
    by (CONV_TAC FUN_EQ_CONV >> gen_tac >> BETA_TAC >>
        rewrite_tac[stretching_vorticity_def]) >>
  `lderiv (\x. stretching_velocity A c x t) =
   (\x. A * stretching_height A c t /
        (x pow 2 + stretching_height A c t pow 2))`
    by (CONV_TAC FUN_EQ_CONV >> gen_tac >> BETA_TAC >>
        MATCH_MP_TAC lderiv_eq >> MATCH_MP_TAC stretching_velocity_diffl >>
        first_assum ACCEPT_TAC) >>
  pop_assum SUBST1_TAC >> pop_assum SUBST1_TAC >>
  first_x_assum MATCH_MP_TAC >> first_assum ACCEPT_TAC
QED

(* Stretching.isClassicalSolutionOn, from the level 3 Poisson pair family.   *)
Theorem stretching_is_classical_solution_on_of_pair:
  (!A b. 0 < b ==>
     is_hilbert_pair (\x. -(A * x) / (x pow 2 + b pow 2))
                     (\x. A * b / (x pow 2 + b pow 2))) ==>
  !A c. 0 < A ==>
    is_classical_solution_on 0 (stretching_fields A c)
      {t | 0 <= t /\ t < 2 * c / A}
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  rewrite_tac[is_classical_solution_on_def, satisfies_biot_savart_on_def] >>
  rpt conj_tac
  >- (MATCH_MP_TAC stretching_has_classical_regularity_on >>
      first_assum ACCEPT_TAC)
  >- (MATCH_MP_TAC stretching_satisfies_transport_equation_on >>
      first_assum ACCEPT_TAC) >>
  rewrite_tac[in_ico, stretching_fields_vorticity,
              stretching_fields_velocity] >>
  rpt strip_tac >>
  `0 < stretching_height A c t` by metis_tac[stretching_height_pos] >>
  first_x_assum (mp_tac o MATCH_MP stretching_biot_savart_of_pair) >>
  disch_then MATCH_MP_TAC >> first_assum ACCEPT_TAC
QED

(* Stretching.blowup, from the level 3 Poisson pair family.                  *)
Theorem stretching_blowup_of_pair:
  (!A b. 0 < b ==>
     is_hilbert_pair (\x. -(A * x) / (x pow 2 + b pow 2))
                     (\x. A * b / (x pow 2 + b pow 2))) ==>
  !A c. 0 < A ==> 0 < c ==>
    let Tb = 2 * c / A; w = ode_solution 2 (A / (2 * c)) in
    is_classical_solution_on 0 (stretching_fields A c)
      {t | 0 <= t /\ t < Tb} /\
    (!x. (stretching_fields A c).vorticity x 0 =
         -(A * x) / (x pow 2 + c pow 2)) /\
    (!t. (stretching_fields A c).velocity 0 t = 0) /\
    (!x t. abs ((stretching_fields A c).velocity x t) <= A * (pi / 2)) /\
    (!t. t IN {t | 0 <= t /\ t < Tb} ==>
       is_greatest
         (IMAGE (\x. abs ((stretching_fields A c).vorticity x t)) UNIV)
         (w t) /\
       lderiv (\x. (stretching_fields A c).velocity x t) 0 = 2 * w t) /\
    Tb = ode_blow_up_time 2 (A / (2 * c)) /\
    tendsto_left_at_top w Tb
Proof
  strip_tac >> rpt gen_tac >> rpt strip_tac >>
  rewrite_tac[LET_THM] >> BETA_TAC >>
  `2 * c / A = ode_blow_up_time 2 (A / (2 * c))`
    by (rewrite_tac[ode_blow_up_time_two] >>
        `A <> 0 /\ c <> 0` by (ntac 2 (pop_assum mp_tac) >> REAL_ARITH_TAC) >>
        ntac 2 (pop_assum mp_tac) >> rpt (pop_assum kall_tac) >>
        RealField.REAL_FIELD_TAC) >>
  rpt conj_tac
  >- (first_x_assum
        (mp_tac o MATCH_MP stretching_is_classical_solution_on_of_pair) >>
      disch_then MATCH_MP_TAC >> first_assum ACCEPT_TAC)
  >- rewrite_tac[stretching_vorticity_zero]
  >- rewrite_tac[stretching_velocity_origin]
  >- (rpt gen_tac >> MATCH_MP_TAC stretching_velocity_bound >>
      first_assum ACCEPT_TAC)
  >- (rewrite_tac[in_ico, stretching_fields_vorticity,
                  stretching_fields_velocity] >>
      gen_tac >> strip_tac >>
      `0 < stretching_height A c t` by metis_tac[stretching_height_pos] >>
      `ode_solution 2 (A / (2 * c)) t = A / (2 * stretching_height A c t)`
        by metis_tac[stretching_solution_two_eq] >>
      pop_assum SUBST1_TAC >> conj_tac
      >- (MATCH_MP_TAC stretching_is_greatest_abs_vorticity >>
          asm_rewrite_tac[]) >>
      drule_then (qspec_then `0` assume_tac) stretching_velocity_diffl >>
      drule lderiv_eq >> disch_then SUBST1_TAC >>
      qabbrev_tac `b = stretching_height A c t` >>
      `b <> 0` by (qpat_x_assum `0 < b` mp_tac >> REAL_ARITH_TAC) >>
      pop_assum mp_tac >> rpt (pop_assum kall_tac) >> RealField.REAL_FIELD_TAC)
  >- first_assum ACCEPT_TAC >>
  pop_assum SUBST1_TAC >> MATCH_MP_TAC tendsto_ode_solution >> REAL_ARITH_TAC
QED

(* ------------------------------------------------------------------------- *)
(* Level 3.5: GeneralizedCLM                                                 *)
(* ------------------------------------------------------------------------- *)

(* GeneralizedCLM.isHilbertPair, from the level 3.5 Poisson pair family      *)
(* (C = K / b, b the height, x0 = 0).                                        *)
Theorem gclm_biot_savart_of_pair:
  (!C b x0. 0 < b ==>
     is_hilbert_pair
       (\x. C * (-(2 * b * (x - x0)) / (b pow 2 + (x - x0) pow 2) pow 2))
       (\x. C * ((b pow 2 - (x - x0) pow 2) /
                 (b pow 2 + (x - x0) pow 2) pow 2))) ==>
  !k b0 t. 0 < gclm_height k b0 t ==>
    is_hilbert_pair (\x. gclm_vorticity k b0 x t)
                    (lderiv (\x. gclm_velocity k b0 x t))
Proof
  rpt strip_tac >>
  drule gclm_vorticity_eq_deriv_poisson >> disch_then SUBST1_TAC >>
  `lderiv (\x. gclm_velocity k b0 x t) =
   (\x. k / gclm_height k b0 t *
        ((gclm_height k b0 t pow 2 - x pow 2) /
         (gclm_height k b0 t pow 2 + x pow 2) pow 2))`
    by (CONV_TAC FUN_EQ_CONV >> gen_tac >> BETA_TAC >>
        MATCH_MP_TAC lderiv_eq >> MATCH_MP_TAC gclm_velocity_diffl >>
        first_assum ACCEPT_TAC) >>
  pop_assum SUBST1_TAC >>
  first_x_assum (qspecl_then [`k / gclm_height k b0 t`, `gclm_height k b0 t`,
                              `0`] mp_tac) >>
  rewrite_tac[REAL_SUB_RZERO] >> disch_then MATCH_MP_TAC >>
  first_assum ACCEPT_TAC
QED

(* The Biot-Savart law for the solution translated by x0 (the same family    *)
(* with x0, in place of the general IsHilbertPair.translate).                *)
Theorem gclm_biot_savart_translate_of_pair:
  (!C b x0. 0 < b ==>
     is_hilbert_pair
       (\x. C * (-(2 * b * (x - x0)) / (b pow 2 + (x - x0) pow 2) pow 2))
       (\x. C * ((b pow 2 - (x - x0) pow 2) /
                 (b pow 2 + (x - x0) pow 2) pow 2))) ==>
  !k b0 t x0. 0 < gclm_height k b0 t ==>
    is_hilbert_pair
      (\x. (fields_translate (gclm_fields k b0) x0).vorticity x t)
      (lderiv (\x. (fields_translate (gclm_fields k b0) x0).velocity x t))
Proof
  rpt strip_tac >>
  rewrite_tac[fields_translate_vorticity, fields_translate_velocity,
              gclm_fields_vorticity, gclm_fields_velocity] >>
  `(\x. gclm_vorticity k b0 (x - x0) t) =
   (\x. k / gclm_height k b0 t *
        (-(2 * gclm_height k b0 t * (x - x0)) /
         (gclm_height k b0 t pow 2 + (x - x0) pow 2) pow 2))`
    by (CONV_TAC FUN_EQ_CONV >> qx_gen_tac `x` >> BETA_TAC >>
        drule gclm_vorticity_eq_deriv_poisson >>
        disch_then (mp_tac o C AP_THM ``(x : real) - x0``) >> BETA_TAC >>
        disch_then ACCEPT_TAC) >>
  `lderiv (\x. gclm_velocity k b0 (x - x0) t) =
   (\x. k / gclm_height k b0 t *
        ((gclm_height k b0 t pow 2 - (x - x0) pow 2) /
         (gclm_height k b0 t pow 2 + (x - x0) pow 2) pow 2))`
    by (CONV_TAC FUN_EQ_CONV >> qx_gen_tac `x` >> BETA_TAC >>
        qspecl_then [`\y. gclm_velocity k b0 y t`, `x0`, `x`] mp_tac
          lderiv_comp_sub_const >>
        BETA_TAC >> disch_then SUBST1_TAC >>
        MATCH_MP_TAC lderiv_eq >> MATCH_MP_TAC gclm_velocity_diffl >>
        first_assum ACCEPT_TAC) >>
  pop_assum SUBST1_TAC >> pop_assum SUBST1_TAC >>
  first_x_assum MATCH_MP_TAC >> first_assum ACCEPT_TAC
QED

(* GeneralizedCLM.isClassicalSolutionOn, from the level 3.5 family.          *)
Theorem gclm_is_classical_solution_on_of_pair:
  (!C b x0. 0 < b ==>
     is_hilbert_pair
       (\x. C * (-(2 * b * (x - x0)) / (b pow 2 + (x - x0) pow 2) pow 2))
       (\x. C * ((b pow 2 - (x - x0) pow 2) /
                 (b pow 2 + (x - x0) pow 2) pow 2))) ==>
  !k b0. 0 < k ==>
    is_classical_solution_on (1 / 2) (gclm_fields k b0)
      {t | t < 8 * b0 pow 3 / (3 * k)}
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  rewrite_tac[is_classical_solution_on_def, satisfies_biot_savart_on_def] >>
  rpt conj_tac
  >- (MATCH_MP_TAC gclm_has_classical_regularity_on >> first_assum ACCEPT_TAC)
  >- (MATCH_MP_TAC gclm_satisfies_transport_equation_on >>
      first_assum ACCEPT_TAC) >>
  rewrite_tac[in_iio, gclm_fields_vorticity, gclm_fields_velocity] >>
  rpt strip_tac >>
  `0 < gclm_height k b0 t` by metis_tac[gclm_cube_pos, gclm_height_pos] >>
  first_x_assum (mp_tac o MATCH_MP gclm_biot_savart_of_pair) >>
  disch_then MATCH_MP_TAC >> first_assum ACCEPT_TAC
QED

(* GeneralizedCLM.isClassicalSolutionOn_translate, from the level 3.5        *)
(* family.                                                                   *)
Theorem gclm_is_classical_solution_on_translate_of_pair:
  (!C b x0. 0 < b ==>
     is_hilbert_pair
       (\x. C * (-(2 * b * (x - x0)) / (b pow 2 + (x - x0) pow 2) pow 2))
       (\x. C * ((b pow 2 - (x - x0) pow 2) /
                 (b pow 2 + (x - x0) pow 2) pow 2))) ==>
  !k b0. 0 < k ==> !x0.
    is_classical_solution_on (1 / 2) (fields_translate (gclm_fields k b0) x0)
      {t | t < 8 * b0 pow 3 / (3 * k)}
Proof
  strip_tac >> rpt gen_tac >> strip_tac >> gen_tac >>
  rewrite_tac[is_classical_solution_on_def, satisfies_biot_savart_on_def] >>
  rpt conj_tac
  >- (MATCH_MP_TAC has_classical_regularity_on_translate >>
      MATCH_MP_TAC gclm_has_classical_regularity_on >> first_assum ACCEPT_TAC)
  >- (MATCH_MP_TAC satisfies_transport_equation_on_translate >>
      MATCH_MP_TAC gclm_satisfies_transport_equation_on >>
      first_assum ACCEPT_TAC) >>
  rewrite_tac[in_iio] >> rpt strip_tac >>
  `0 < gclm_height k b0 t` by metis_tac[gclm_cube_pos, gclm_height_pos] >>
  first_x_assum (mp_tac o MATCH_MP gclm_biot_savart_translate_of_pair) >>
  disch_then MATCH_MP_TAC >> first_assum ACCEPT_TAC
QED

(* GeneralizedCLM.blowup, from the level 3.5 Poisson pair family.            *)
Theorem gclm_blowup_of_pair:
  (!C b x0. 0 < b ==>
     is_hilbert_pair
       (\x. C * (-(2 * b * (x - x0)) / (b pow 2 + (x - x0) pow 2) pow 2))
       (\x. C * ((b pow 2 - (x - x0) pow 2) /
                 (b pow 2 + (x - x0) pow 2) pow 2))) ==>
  !k b0. 0 < k ==> 0 < b0 ==> !x0.
    let Tb = 8 * b0 pow 3 / (3 * k);
        w = ode_solution 2 (3 * k / (8 * b0 pow 3));
        fs = fields_translate (gclm_fields k b0) x0 in
    is_classical_solution_on (1 / 2) fs {t | t < Tb} /\
    (!x. fs.vorticity x 0 =
         -(2 * k * (x - x0)) / ((x - x0) pow 2 + b0 pow 2) pow 2) /\
    (!t. fs.velocity x0 t = 0) /\
    (!t. t < Tb ==>
       (!x. has_hilbert_pv (\y. fs.vorticity y t) x
              (lderiv (\y. fs.velocity y t) x)) /\
       is_greatest (IMAGE (\x. abs (fs.vorticity x t)) UNIV) (sqrt 3 * w t) /\
       lderiv (\x. fs.velocity x t) x0 = 8 / 3 * w t /\
       lintegrable (\x. fs.velocity x t pow 2) /\
       lint (\x. fs.velocity x t pow 2) = 4 * pi * k / 3 * w t /\
       !x. fs.vorticity x t =
           inv (Tb - t) * gclm_profile k ((x - x0) / lrpow (Tb - t) (1 / 3))) /\
    Tb = ode_blow_up_time 2 (3 * k / (8 * b0 pow 3)) /\
    tendsto_left_at_top w Tb
Proof
  strip_tac >> rpt gen_tac >> strip_tac >> strip_tac >> gen_tac >>
  rewrite_tac[LET_THM] >> BETA_TAC >> rpt conj_tac
  >- (first_x_assum
        (mp_tac o MATCH_MP gclm_is_classical_solution_on_translate_of_pair) >>
      disch_then (qspecl_then [`k`, `b0`] mp_tac) >> asm_rewrite_tac[] >>
      disch_then (qspec_then `x0` ACCEPT_TAC))
  >- (gen_tac >> MATCH_MP_TAC gclm_translate_vorticity_zero >>
      first_assum ACCEPT_TAC)
  >- rewrite_tac[gclm_translate_velocity_center]
  >- (gen_tac >> strip_tac >>
      qspecl_then [`k`, `b0`, `x0`, `t`] mp_tac
        gclm_translate_integral_sq_velocity >>
      asm_rewrite_tac[] >> strip_tac >> asm_rewrite_tac[] >> rpt conj_tac
      >- (qspecl_then [`k`, `b0`, `t`] mp_tac gclm_has_hilbert_pv_translate >>
          asm_rewrite_tac[] >> disch_then (qspec_then `x0` mp_tac) >>
          asm_rewrite_tac[])
      >- (MATCH_MP_TAC gclm_translate_is_greatest_abs_vorticity >>
          asm_rewrite_tac[])
      >- (MATCH_MP_TAC gclm_translate_velocity_deriv_center >>
          asm_rewrite_tac[]) >>
      gen_tac >> MATCH_MP_TAC gclm_translate_vorticity_eq_profile >>
      asm_rewrite_tac[])
  >- MATCH_ACCEPT_TAC gclm_blow_up_time >>
  MATCH_ACCEPT_TAC gclm_tendsto_ode_solution
QED

(* ------------------------------------------------------------------------- *)
(* The final theorems: the *_of_pair theorems applied to the Poisson pair    *)
(* families stretching_poisson_pair (level 3) and gclm_deriv_poisson_pair    *)
(* (level 3.5) of PDEPoissonPairScript.sml.                                  *)
(* ------------------------------------------------------------------------- *)

(* Stretching.isHilbertPair.                                                 *)
Theorem stretching_is_hilbert_pair:
  !A c t. 0 < stretching_height A c t ==>
    is_hilbert_pair (\x. stretching_vorticity A c x t)
                    (lderiv (\x. stretching_velocity A c x t))
Proof
  MATCH_ACCEPT_TAC
    (MATCH_MP stretching_biot_savart_of_pair
       PDEPoissonPairTheory.stretching_poisson_pair)
QED

(* Stretching.isClassicalSolutionOn.                                         *)
Theorem stretching_is_classical_solution_on:
  !A c. 0 < A ==>
    is_classical_solution_on 0 (stretching_fields A c)
      {t | 0 <= t /\ t < 2 * c / A}
Proof
  MATCH_ACCEPT_TAC
    (MATCH_MP stretching_is_classical_solution_on_of_pair
       PDEPoissonPairTheory.stretching_poisson_pair)
QED

(* Stretching.blowup (level 3 of BlowupZoo).                                 *)
Theorem stretching_blowup:
  !A c. 0 < A ==> 0 < c ==>
    let Tb = 2 * c / A; w = ode_solution 2 (A / (2 * c)) in
    is_classical_solution_on 0 (stretching_fields A c)
      {t | 0 <= t /\ t < Tb} /\
    (!x. (stretching_fields A c).vorticity x 0 =
         -(A * x) / (x pow 2 + c pow 2)) /\
    (!t. (stretching_fields A c).velocity 0 t = 0) /\
    (!x t. abs ((stretching_fields A c).velocity x t) <= A * (pi / 2)) /\
    (!t. t IN {t | 0 <= t /\ t < Tb} ==>
       is_greatest
         (IMAGE (\x. abs ((stretching_fields A c).vorticity x t)) UNIV)
         (w t) /\
       lderiv (\x. (stretching_fields A c).velocity x t) 0 = 2 * w t) /\
    Tb = ode_blow_up_time 2 (A / (2 * c)) /\
    tendsto_left_at_top w Tb
Proof
  MATCH_ACCEPT_TAC
    (MATCH_MP stretching_blowup_of_pair
       PDEPoissonPairTheory.stretching_poisson_pair)
QED

(* GeneralizedCLM.isHilbertPair.                                             *)
Theorem gclm_is_hilbert_pair:
  !k b0 t. 0 < gclm_height k b0 t ==>
    is_hilbert_pair (\x. gclm_vorticity k b0 x t)
                    (lderiv (\x. gclm_velocity k b0 x t))
Proof
  MATCH_ACCEPT_TAC
    (MATCH_MP gclm_biot_savart_of_pair
       PDEPoissonPairTheory.gclm_deriv_poisson_pair)
QED

(* GeneralizedCLM.isClassicalSolutionOn.                                     *)
Theorem gclm_is_classical_solution_on:
  !k b0. 0 < k ==>
    is_classical_solution_on (1 / 2) (gclm_fields k b0)
      {t | t < 8 * b0 pow 3 / (3 * k)}
Proof
  MATCH_ACCEPT_TAC
    (MATCH_MP gclm_is_classical_solution_on_of_pair
       PDEPoissonPairTheory.gclm_deriv_poisson_pair)
QED

(* GeneralizedCLM.isClassicalSolutionOn_translate.                           *)
Theorem gclm_is_classical_solution_on_translate:
  !k b0. 0 < k ==> !x0.
    is_classical_solution_on (1 / 2) (fields_translate (gclm_fields k b0) x0)
      {t | t < 8 * b0 pow 3 / (3 * k)}
Proof
  MATCH_ACCEPT_TAC
    (MATCH_MP gclm_is_classical_solution_on_translate_of_pair
       PDEPoissonPairTheory.gclm_deriv_poisson_pair)
QED

(* GeneralizedCLM.blowup (level 3.5 of BlowupZoo).                           *)
Theorem gclm_blowup:
  !k b0. 0 < k ==> 0 < b0 ==> !x0.
    let Tb = 8 * b0 pow 3 / (3 * k);
        w = ode_solution 2 (3 * k / (8 * b0 pow 3));
        fs = fields_translate (gclm_fields k b0) x0 in
    is_classical_solution_on (1 / 2) fs {t | t < Tb} /\
    (!x. fs.vorticity x 0 =
         -(2 * k * (x - x0)) / ((x - x0) pow 2 + b0 pow 2) pow 2) /\
    (!t. fs.velocity x0 t = 0) /\
    (!t. t < Tb ==>
       (!x. has_hilbert_pv (\y. fs.vorticity y t) x
              (lderiv (\y. fs.velocity y t) x)) /\
       is_greatest (IMAGE (\x. abs (fs.vorticity x t)) UNIV) (sqrt 3 * w t) /\
       lderiv (\x. fs.velocity x t) x0 = 8 / 3 * w t /\
       lintegrable (\x. fs.velocity x t pow 2) /\
       lint (\x. fs.velocity x t pow 2) = 4 * pi * k / 3 * w t /\
       !x. fs.vorticity x t =
           inv (Tb - t) * gclm_profile k ((x - x0) / lrpow (Tb - t) (1 / 3))) /\
    Tb = ode_blow_up_time 2 (3 * k / (8 * b0 pow 3)) /\
    tendsto_left_at_top w Tb
Proof
  MATCH_ACCEPT_TAC
    (MATCH_MP gclm_blowup_of_pair
       PDEPoissonPairTheory.gclm_deriv_poisson_pair)
QED

val _ = export_theory ();

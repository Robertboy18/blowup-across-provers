(* ========================================================================= *)
(* Level 3.5 of BlowupZoo, the generalized Constantin-Lax-Majda model        *)
(* w_t + u w_x / 2 = u_x w, u_x = H w: the explicit fields and their         *)
(* properties that do not involve the Hilbert transform or integrals.        *)
(*                                                                           *)
(* Ports of GeneralizedCLM.height, vorticity, velocity, fields, profile,     *)
(* cube_pos, height_pos, height_pow_three, hasDerivAt_height,                *)
(* hasDerivAt_vorticity, hasDerivAt_velocity, vorticity_eq_deriv_poisson,    *)
(* solution_two_eq, isGreatest_abs_vorticity, vorticity_eq_profile and       *)
(* profile_sqrt (GeneralizedCLM/Blowup.lean), with the regularity and        *)
(* transport parts of GeneralizedCLM.isClassicalSolutionOn. x ^ (1/3 : R) is *)
(* lrpow x (1 / 3), HasDerivAt f f' x is (f diffl f') x, Set.range f is      *)
(* IMAGE f UNIV, Iio T is {t | t < T} and the square root is sqrt. Lean's K *)
(* is k here (K is the K combinator).                                        *)
(* ========================================================================= *)

open HolKernel Parse boolLib bossLib;
open realTheory realLib transcTheory limTheory pairTheory pred_setTheory
     PDECalculusTheory PDENonlinearHeatTheory PDEDeGregorioTheory;

val _ = new_theory "PDEGeneralizedCLM";

(* GeneralizedCLM.height K b0 t = (b0^3 - 3 K t / 8) ^ (1 / 3 : R).         *)
Definition gclm_height_def:
  gclm_height (k : real) (b0 : real) (t : real) =
    lrpow (b0 pow 3 - 3 * k * t / 8) (1 / 3)
End

(* GeneralizedCLM.vorticity K b0 x t = -(2 K x) / (x^2 + b^2)^2.            *)
Definition gclm_vorticity_def:
  gclm_vorticity (k : real) (b0 : real) (x : real) (t : real) =
    -(2 * k * x) / (x pow 2 + gclm_height k b0 t pow 2) pow 2
End

(* GeneralizedCLM.velocity K b0 x t = K x / (b (x^2 + b^2)).                *)
Definition gclm_velocity_def:
  gclm_velocity (k : real) (b0 : real) (x : real) (t : real) =
    k * x / (gclm_height k b0 t * (x pow 2 + gclm_height k b0 t pow 2))
End

(* GeneralizedCLM.fields K b0 = <vorticity K b0, velocity K b0>.            *)
Definition gclm_fields_def:
  gclm_fields (k : real) (b0 : real) =
    <| vorticity := gclm_vorticity k b0; velocity := gclm_velocity k b0 |>
End

(* GeneralizedCLM.profile K xi = -(2 K xi) / (xi^2 + beta^2)^2 with          *)
(* beta = (3 K / 8) ^ (1 / 3 : R).                                           *)
Definition gclm_profile_def:
  gclm_profile (k : real) (xi : real) =
    -(2 * k * xi) / (xi pow 2 + lrpow (3 * k / 8) (1 / 3) pow 2) pow 2
End

Theorem gclm_fields_vorticity:
  !k b0. (gclm_fields k b0).vorticity = gclm_vorticity k b0
Proof
  rw[gclm_fields_def]
QED

Theorem gclm_fields_velocity:
  !k b0. (gclm_fields k b0).velocity = gclm_velocity k b0
Proof
  rw[gclm_fields_def]
QED

(* ------------------------------------------------------------------------- *)
(* Derivatives through Diff.DIFF_CONV                                        *)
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

Theorem diffl_eq_value[local]:
  !f l m x. (f diffl l) x /\ l = m ==> (f diffl m) x
Proof
  rpt strip_tac >> metis_tac[]
QED

(* Reduces a goal (f diffl m) x, f a lambda term, to the side conditions of  *)
(* Diff.DIFF_CONV f at x and the equation of its derivative with m.          *)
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

Theorem sum_sq_pos[local]:
  !x b : real. 0 < b ==> 0 < x pow 2 + b pow 2
Proof
  rpt strip_tac >>
  `0 <= x pow 2` by rewrite_tac[REAL_LE_POW2] >>
  `0 < b pow 2` by (irule REAL_POW_LT >> asm_rewrite_tac[]) >>
  pop_assum mp_tac >> pop_assum mp_tac >> REAL_ARITH_TAC
QED

(* ------------------------------------------------------------------------- *)
(* The height                                                                *)
(* ------------------------------------------------------------------------- *)

(* GeneralizedCLM.cube_pos.                                                  *)
Theorem gclm_cube_pos:
  !k b0 t : real. 0 < k /\ t < 8 * b0 pow 3 / (3 * k) ==>
           0 < b0 pow 3 - 3 * k * t / 8
Proof
  rpt strip_tac >>
  `0 < 3 * k` by (qpat_x_assum `0 < k` mp_tac >> REAL_ARITH_TAC) >>
  `t * (3 * k) < 8 * b0 pow 3` by metis_tac[REAL_LT_RDIV_EQ] >>
  pop_assum mp_tac >> REAL_ARITH_TAC
QED

(* GeneralizedCLM.height_pos.                                                *)
Theorem gclm_height_pos:
  !k b0 t : real. 0 < b0 pow 3 - 3 * k * t / 8 ==> 0 < gclm_height k b0 t
Proof
  rw[gclm_height_def, lrpow_pos]
QED

(* GeneralizedCLM.height_pow_three.                                          *)
Theorem gclm_height_pow_three:
  !k b0 t : real. 0 < b0 pow 3 - 3 * k * t / 8 ==>
           gclm_height k b0 t pow 3 = b0 pow 3 - 3 * k * t / 8
Proof
  rw[gclm_height_def, lrpow_third_pow_three]
QED

(* GeneralizedCLM.hasDerivAt_height: b' = -K / (8 b^2).                      *)
Theorem gclm_height_diffl:
  !k b0 t : real. 0 < b0 pow 3 - 3 * k * t / 8 ==>
    (gclm_height k b0 diffl (-k / (8 * gclm_height k b0 t pow 2))) t
Proof
  rpt strip_tac >>
  `((\t. b0 pow 3 - 3 * k * t / 8) diffl (-(3 * k / 8))) t`
    by (diffl_conv_tac >> REAL_ARITH_TAC) >>
  drule_then (qspec_then `1 / 3` mp_tac) lrpow_diffl >> BETA_TAC >>
  disch_then drule >>
  `gclm_height k b0 = \t. lrpow (b0 pow 3 - 3 * k * t / 8) (1 / 3)`
    by rw[FUN_EQ_THM, gclm_height_def] >>
  pop_assum SUBST1_TAC >>
  disch_then (fn th => MATCH_MP_TAC (MATCH_MP diffl_value th)) >>
  BETA_TAC >> rewrite_tac[GSYM gclm_height_def] >>
  `gclm_height k b0 t pow 3 = b0 pow 3 - 3 * k * t / 8`
    by metis_tac[gclm_height_pow_three] >>
  pop_assum (SUBST1_TAC o SYM) >>
  `0 < gclm_height k b0 t` by metis_tac[gclm_height_pos] >>
  `gclm_height k b0 t <> 0` by (pop_assum mp_tac >> REAL_ARITH_TAC) >>
  pop_assum mp_tac >> rpt (pop_assum kall_tac) >> RealField.REAL_FIELD_TAC
QED

(* ------------------------------------------------------------------------- *)
(* The derivatives of the fields                                             *)
(* ------------------------------------------------------------------------- *)

(* GeneralizedCLM.hasDerivAt_vorticity: w_t = -(K^2 x) / (b (x^2 + b^2)^3). *)
Theorem gclm_vorticity_diffl:
  !k b0 x t : real. 0 < b0 pow 3 - 3 * k * t / 8 ==>
    (gclm_vorticity k b0 x diffl
       (-(k pow 2 * x) /
        (gclm_height k b0 t * (x pow 2 + gclm_height k b0 t pow 2) pow 3))) t
Proof
  rpt strip_tac >>
  drule gclm_height_diffl >> strip_tac >>
  `0 < gclm_height k b0 t` by metis_tac[gclm_height_pos] >>
  `0 < x pow 2 + gclm_height k b0 t pow 2` by metis_tac[sum_sq_pos] >>
  `x pow 2 + gclm_height k b0 t pow 2 <> 0`
    by (pop_assum mp_tac >> REAL_ARITH_TAC) >>
  `gclm_height k b0 t <> 0`
    by (qpat_x_assum `0 < gclm_height _ _ _` mp_tac >> REAL_ARITH_TAC) >>
  `gclm_vorticity k b0 x =
   \t. (\c. -(2 * k * x) / (x pow 2 + c pow 2) pow 2) (gclm_height k b0 t)`
    by rw[FUN_EQ_THM, gclm_vorticity_def] >>
  pop_assum SUBST1_TAC >> MATCH_MP_TAC diffl_eq_value >>
  qexists_tac `8 * k * x * gclm_height k b0 t /
               (x pow 2 + gclm_height k b0 t pow 2) pow 3 *
               (-k / (8 * gclm_height k b0 t pow 2))` >>
  conj_tac
  >- (MATCH_MP_TAC DIFF_CHAIN >> asm_rewrite_tac[] >>
      diffl_conv_tac >> conj_tac
      >- (MATCH_MP_TAC POW_NZ >> first_assum ACCEPT_TAC) >>
      CONV_TAC reduceLib.REDUCE_CONV >>
      ntac 2 (pop_assum mp_tac) >> rpt (pop_assum kall_tac) >>
      RealField.REAL_FIELD_TAC) >>
  ntac 2 (pop_assum mp_tac) >> rpt (pop_assum kall_tac) >>
  RealField.REAL_FIELD_TAC
QED

(* GeneralizedCLM.hasDerivAt_velocity: u_x = (K / b) (b^2 - x^2) / (b^2 + x^2)^2. *)
Theorem gclm_velocity_diffl:
  !k b0 x t : real. 0 < gclm_height k b0 t ==>
    ((\y. gclm_velocity k b0 y t) diffl
       (k / gclm_height k b0 t *
        ((gclm_height k b0 t pow 2 - x pow 2) /
         (gclm_height k b0 t pow 2 + x pow 2) pow 2))) x
Proof
  rpt strip_tac >> qabbrev_tac `b = gclm_height k b0 t` >>
  `b <> 0` by (qpat_x_assum `0 < b` mp_tac >> REAL_ARITH_TAC) >>
  `0 < x pow 2 + b pow 2` by metis_tac[sum_sq_pos] >>
  `x pow 2 + b pow 2 <> 0` by (pop_assum mp_tac >> REAL_ARITH_TAC) >>
  `(\y. gclm_velocity k b0 y t) = (\y. k * y / (b * (y pow 2 + b pow 2)))`
    by rw[FUN_EQ_THM, gclm_velocity_def, Abbr `b`] >>
  pop_assum SUBST1_TAC >> diffl_conv_tac >> conj_tac
  >- asm_rewrite_tac[REAL_ENTIRE] >>
  CONV_TAC reduceLib.REDUCE_CONV >>
  qpat_x_assum `x pow 2 + _ <> 0` mp_tac >> qpat_x_assum `b <> 0` mp_tac >>
  rpt (pop_assum kall_tac) >> RealField.REAL_FIELD_TAC
QED

(* The space derivative of the vorticity, (6 K x^2 - 2 K b^2) / (x^2 + b^2)^3. *)
Theorem gclm_vorticity_space_diffl[local]:
  !k b0 x t : real. 0 < gclm_height k b0 t ==>
    ((\y. gclm_vorticity k b0 y t) diffl
       ((6 * k * x pow 2 - 2 * k * gclm_height k b0 t pow 2) /
        (x pow 2 + gclm_height k b0 t pow 2) pow 3)) x
Proof
  rpt strip_tac >> qabbrev_tac `b = gclm_height k b0 t` >>
  `0 < x pow 2 + b pow 2` by metis_tac[sum_sq_pos] >>
  `x pow 2 + b pow 2 <> 0` by (pop_assum mp_tac >> REAL_ARITH_TAC) >>
  `(\y. gclm_vorticity k b0 y t) =
   (\y. -(2 * k * y) / (y pow 2 + b pow 2) pow 2)`
    by rw[FUN_EQ_THM, gclm_vorticity_def, Abbr `b`] >>
  pop_assum SUBST1_TAC >> diffl_conv_tac >> conj_tac
  >- (MATCH_MP_TAC POW_NZ >> first_assum ACCEPT_TAC) >>
  CONV_TAC reduceLib.REDUCE_CONV >>
  pop_assum mp_tac >> rpt (pop_assum kall_tac) >>
  RealField.REAL_FIELD_TAC
QED

(* GeneralizedCLM.vorticity_eq_deriv_poisson: w = (K / b) times the          *)
(* derivative -2 b x / (b^2 + x^2)^2 of the Poisson kernel.                  *)
Theorem gclm_vorticity_eq_deriv_poisson:
  !k b0 t : real. 0 < gclm_height k b0 t ==>
    (\x. gclm_vorticity k b0 x t) =
    (\x. k / gclm_height k b0 t *
         (-(2 * gclm_height k b0 t * x) /
          (gclm_height k b0 t pow 2 + x pow 2) pow 2))
Proof
  rpt strip_tac >> rewrite_tac[FUN_EQ_THM] >> BETA_TAC >> gen_tac >>
  rewrite_tac[gclm_vorticity_def] >> qabbrev_tac `b = gclm_height k b0 t` >>
  `b <> 0` by (qpat_x_assum `0 < b` mp_tac >> REAL_ARITH_TAC) >>
  `0 < x pow 2 + b pow 2` by metis_tac[sum_sq_pos] >>
  `x pow 2 + b pow 2 <> 0` by (pop_assum mp_tac >> REAL_ARITH_TAC) >>
  qpat_x_assum `x pow 2 + _ <> 0` mp_tac >> qpat_x_assum `b <> 0` mp_tac >>
  rpt (pop_assum kall_tac) >> RealField.REAL_FIELD_TAC
QED

(* ------------------------------------------------------------------------- *)
(* The level-0 solution and the maximum of |w|                               *)
(* ------------------------------------------------------------------------- *)

(* GeneralizedCLM.solution_two_eq: w = odeSolution 2 (3 K / (8 b0^3)) is    *)
(* 3 K / (8 b^3).                                                            *)
Theorem gclm_solution_two_eq:
  !k b0 t : real. 0 < k /\ 0 < b0 pow 3 - 3 * k * t / 8 ==>
    ode_solution 2 (3 * k / (8 * b0 pow 3)) t =
    3 * k / (8 * gclm_height k b0 t pow 3)
Proof
  rpt strip_tac >>
  `gclm_height k b0 t pow 3 = b0 pow 3 - 3 * k * t / 8`
    by metis_tac[gclm_height_pow_three] >>
  pop_assum SUBST1_TAC >> rewrite_tac[ode_solution_two] >>
  `k <> 0` by (qpat_x_assum `0 < k` mp_tac >> REAL_ARITH_TAC) >>
  `b0 pow 3 - 3 * k * t / 8 <> 0`
    by (qpat_x_assum `0 < _ - _` mp_tac >> REAL_ARITH_TAC) >>
  Cases_on `b0 = 0`
  >- (pop_assum SUBST_ALL_TAC >>
      `(0 : real) pow 3 = 0` by REAL_ARITH_TAC >> pop_assum SUBST_ALL_TAC >>
      `t <> 0`
        by (strip_tac >> qpat_x_assum `0 < _ - _` mp_tac >>
            asm_rewrite_tac[] >> REAL_ARITH_TAC) >>
      rewrite_tac[REAL_MUL_RZERO, real_div, REAL_INV_0, REAL_SUB_LZERO] >>
      qpat_x_assum `t <> 0` mp_tac >> qpat_x_assum `k <> 0` mp_tac >>
      rpt (pop_assum kall_tac) >> RealField.REAL_FIELD_TAC) >>
  ntac 3 (pop_assum mp_tac) >> rpt (pop_assum kall_tac) >>
  RealField.REAL_FIELD_TAC
QED

Theorem sqrt3_facts[local]:
  0 < sqrt (3 : real) /\ sqrt (3 : real) pow 2 = 3
Proof
  conj_tac
  >- (MATCH_MP_TAC SQRT_POS_LT >> REAL_ARITH_TAC) >>
  MATCH_MP_TAC SQRT_POW_2 >> REAL_ARITH_TAC
QED

(* 3 sqrt 3 (y^2 + b^2)^2 - 16 b^3 y factors as                              *)
(* (sqrt 3 y - b)^2 (sqrt 3 y^2 + 2 b y + 3 sqrt 3 b^2).                     *)
Theorem max_vorticity_bound[local]:
  !k b y : real. 0 < k /\ 0 < b /\ 0 <= y ==>
    2 * k * y / (y pow 2 + b pow 2) pow 2 <= sqrt 3 * (3 * k / (8 * b pow 3))
Proof
  rpt strip_tac >> strip_assume_tac sqrt3_facts >>
  qabbrev_tac `s = sqrt (3 : real)` >>
  `b <> 0` by (qpat_x_assum `0 < b` mp_tac >> REAL_ARITH_TAC) >>
  `0 < y pow 2 + b pow 2` by metis_tac[sum_sq_pos] >>
  `y pow 2 + b pow 2 <> 0` by (pop_assum mp_tac >> REAL_ARITH_TAC) >>
  `s * (3 * k / (8 * b pow 3)) - 2 * k * y / (y pow 2 + b pow 2) pow 2 =
   k * ((s * y - b) pow 2 * (s * y pow 2 + 2 * b * y + 3 * s * b pow 2)) /
   (8 * b pow 3 * (y pow 2 + b pow 2) pow 2)`
    by (qpat_x_assum `y pow 2 + _ <> 0` mp_tac >>
        qpat_x_assum `b <> 0` mp_tac >> qpat_x_assum `s pow 2 = 3` mp_tac >>
        rpt (pop_assum kall_tac) >> RealField.REAL_FIELD_TAC) >>
  `0 <= k * ((s * y - b) pow 2 * (s * y pow 2 + 2 * b * y + 3 * s * b pow 2)) /
        (8 * b pow 3 * (y pow 2 + b pow 2) pow 2)`
    by (MATCH_MP_TAC REAL_LE_DIV >> conj_tac
        >- (MATCH_MP_TAC REAL_LE_MUL >> conj_tac
            >- (qpat_x_assum `0 < k` mp_tac >> REAL_ARITH_TAC) >>
            MATCH_MP_TAC REAL_LE_MUL >> rewrite_tac[REAL_LE_POW2] >>
            `0 <= s * y pow 2` by
              (MATCH_MP_TAC REAL_LE_MUL >> rewrite_tac[REAL_LE_POW2] >>
               qpat_x_assum `0 < s` mp_tac >> REAL_ARITH_TAC) >>
            `0 <= b * y` by
              (MATCH_MP_TAC REAL_LE_MUL >> asm_rewrite_tac[] >>
               qpat_x_assum `0 < b` mp_tac >> REAL_ARITH_TAC) >>
            `0 <= s * b pow 2` by
              (MATCH_MP_TAC REAL_LE_MUL >> rewrite_tac[REAL_LE_POW2] >>
               qpat_x_assum `0 < s` mp_tac >> REAL_ARITH_TAC) >>
            ntac 3 (pop_assum mp_tac) >> REAL_ARITH_TAC) >>
        MATCH_MP_TAC REAL_LE_MUL >> rewrite_tac[REAL_LE_POW2] >>
        `0 < b pow 3` by (MATCH_MP_TAC REAL_POW_LT >> asm_rewrite_tac[]) >>
        pop_assum mp_tac >> REAL_ARITH_TAC) >>
  ntac 2 (pop_assum mp_tac) >> REAL_ARITH_TAC
QED

(* GeneralizedCLM.isGreatest_abs_vorticity: max |w (., t)| is                *)
(* sqrt 3 * (3 K / (8 b^3)), attained at x = b / sqrt 3.                     *)
Theorem gclm_is_greatest_abs_vorticity:
  !k b0 t : real. 0 < k /\ 0 < gclm_height k b0 t ==>
    is_greatest (IMAGE (\x. abs (gclm_vorticity k b0 x t)) UNIV)
                (sqrt 3 * (3 * k / (8 * gclm_height k b0 t pow 3)))
Proof
  rpt strip_tac >> rewrite_tac[gclm_vorticity_def] >>
  qabbrev_tac `b = gclm_height k b0 t` >>
  `b <> 0` by (qpat_x_assum `0 < b` mp_tac >> REAL_ARITH_TAC) >>
  `!x. abs (-(2 * k * x) / (x pow 2 + b pow 2) pow 2) =
       2 * k * abs x / (abs x pow 2 + b pow 2) pow 2`
    by (gen_tac >> rewrite_tac[REAL_POW2_ABS] >>
        `0 < x pow 2 + b pow 2` by metis_tac[sum_sq_pos] >>
        `0 < (x pow 2 + b pow 2) pow 2` by
          (MATCH_MP_TAC REAL_POW_LT >> asm_rewrite_tac[]) >>
        rewrite_tac[real_div, REAL_MUL_LNEG, ABS_NEG, ABS_MUL] >>
        `abs (inv ((x pow 2 + b pow 2) pow 2)) =
         inv ((x pow 2 + b pow 2) pow 2)`
          by (rewrite_tac[ABS_REFL] >> MATCH_MP_TAC REAL_LE_INV >>
              pop_assum mp_tac >> REAL_ARITH_TAC) >>
        `abs (2 : real) = 2 /\ abs k = k`
          by (rewrite_tac[ABS_REFL] >> qpat_x_assum `0 < k` mp_tac >>
              REAL_ARITH_TAC) >>
        asm_rewrite_tac[]) >>
  rewrite_tac[is_greatest_def, IN_IMAGE, IN_UNIV] >> BETA_TAC >>
  asm_rewrite_tac[] >> conj_tac
  >- (qexists_tac `b / sqrt 3` >> strip_assume_tac sqrt3_facts >>
      `0 < b / sqrt 3` by (MATCH_MP_TAC REAL_LT_DIV >> asm_rewrite_tac[]) >>
      `abs (b / sqrt 3) = b / sqrt 3`
        by (rewrite_tac[ABS_REFL] >> pop_assum mp_tac >> REAL_ARITH_TAC) >>
      pop_assum SUBST1_TAC >> qabbrev_tac `s = sqrt (3 : real)` >>
      `s <> 0` by (qpat_x_assum `0 < s` mp_tac >> REAL_ARITH_TAC) >>
      qpat_x_assum `s <> 0` mp_tac >> qpat_x_assum `b <> 0` mp_tac >>
      qpat_x_assum `s pow 2 = 3` mp_tac >> rpt (pop_assum kall_tac) >>
      RealField.REAL_FIELD_TAC) >>
  rpt strip_tac >> pop_assum SUBST1_TAC >>
  MATCH_MP_TAC max_vorticity_bound >> asm_rewrite_tac[ABS_POS]
QED

(* ------------------------------------------------------------------------- *)
(* The self-similar form                                                     *)
(* ------------------------------------------------------------------------- *)

Theorem lrpow_pow_three_third[local]:
  !s. 0 < s ==> lrpow (s pow 3) (1 / 3) = s
Proof
  rpt strip_tac >>
  `0 < s pow 3` by (MATCH_MP_TAC REAL_POW_LT >> asm_rewrite_tac[]) >>
  rw[lrpow_of_pos, LN_POW] >>
  `&3 * ln s * (1 / 3) = ln s` by REAL_ARITH_TAC >>
  pop_assum SUBST1_TAC >> metis_tac[EXP_LN]
QED

Theorem gclm_height_zero:
  !k b0 : real. 0 < b0 ==> gclm_height k b0 0 = b0
Proof
  rw[gclm_height_def, REAL_MUL_RZERO, REAL_DIV_LZERO, REAL_SUB_RZERO,
     lrpow_pow_three_third]
QED

(* GeneralizedCLM.vorticity_eq_profile: w (x, t) = (T - t)^-1 profile K      *)
(* (x / (T - t) ^ (1 / 3 : R)) before T = 8 b0^3 / (3 K).                    *)
Theorem gclm_vorticity_eq_profile:
  !k b0 x t : real. 0 < k /\ t < 8 * b0 pow 3 / (3 * k) ==>
    gclm_vorticity k b0 x t =
    inv (8 * b0 pow 3 / (3 * k) - t) *
    gclm_profile k (x / lrpow (8 * b0 pow 3 / (3 * k) - t) (1 / 3))
Proof
  rpt strip_tac >>
  `0 < 8 * b0 pow 3 / (3 * k) - t`
    by (qpat_x_assum `t < _` mp_tac >> REAL_ARITH_TAC) >>
  `k <> 0` by (qpat_x_assum `0 < k` mp_tac >> REAL_ARITH_TAC) >>
  `0 < 3 * k / 8`
    by (MATCH_MP_TAC REAL_LT_DIV >> qpat_x_assum `0 < k` mp_tac >>
        REAL_ARITH_TAC) >>
  `b0 pow 3 - 3 * k * t / 8 = 3 * k / 8 * (8 * b0 pow 3 / (3 * k) - t)`
    by (qpat_x_assum `k <> 0` mp_tac >> rpt (pop_assum kall_tac) >>
        RealField.REAL_FIELD_TAC) >>
  `gclm_height k b0 t =
   lrpow (3 * k / 8) (1 / 3) * lrpow (8 * b0 pow 3 / (3 * k) - t) (1 / 3)`
    by (rewrite_tac[gclm_height_def] >> pop_assum SUBST1_TAC >>
        MATCH_MP_TAC lrpow_mul >> asm_rewrite_tac[]) >>
  `lrpow (8 * b0 pow 3 / (3 * k) - t) (1 / 3) pow 3 =
   8 * b0 pow 3 / (3 * k) - t`
    by (MATCH_MP_TAC lrpow_third_pow_three >> asm_rewrite_tac[]) >>
  `0 < lrpow (8 * b0 pow 3 / (3 * k) - t) (1 / 3)`
    by (MATCH_MP_TAC lrpow_pos >> asm_rewrite_tac[]) >>
  `0 < lrpow (3 * k / 8) (1 / 3)`
    by (MATCH_MP_TAC lrpow_pos >> asm_rewrite_tac[]) >>
  rewrite_tac[gclm_vorticity_def, gclm_profile_def] >>
  qpat_x_assum `gclm_height _ _ _ = _` SUBST1_TAC >>
  qabbrev_tac `r = lrpow (8 * b0 pow 3 / (3 * k) - t) (1 / 3)` >>
  qabbrev_tac `be = lrpow (3 * k / 8) (1 / 3)` >>
  qpat_x_assum `r pow 3 = _` (SUBST1_TAC o SYM) >>
  `r <> 0` by (qpat_x_assum `0 < r` mp_tac >> REAL_ARITH_TAC) >>
  `0 < be * r` by (MATCH_MP_TAC REAL_LT_MUL >> asm_rewrite_tac[]) >>
  `0 < x pow 2 + (be * r) pow 2` by metis_tac[sum_sq_pos] >>
  `x pow 2 + (be * r) pow 2 <> 0` by (pop_assum mp_tac >> REAL_ARITH_TAC) >>
  `0 < (x / r) pow 2 + be pow 2` by metis_tac[sum_sq_pos] >>
  `(x / r) pow 2 + be pow 2 <> 0` by (pop_assum mp_tac >> REAL_ARITH_TAC) >>
  qpat_x_assum `(x / r) pow 2 + _ <> 0` mp_tac >>
  qpat_x_assum `x pow 2 + _ <> 0` mp_tac >> qpat_x_assum `r <> 0` mp_tac >>
  rpt (pop_assum kall_tac) >> RealField.REAL_FIELD_TAC
QED

(* GeneralizedCLM.profile_sqrt: at K = sqrt (3 / 8), (3 K / 8) ^ (1 / 3) = K. *)
Theorem gclm_profile_sqrt:
  !xi. gclm_profile (sqrt (3 / 8)) xi =
       -(2 * sqrt (3 / 8) * xi) / (xi pow 2 + sqrt (3 / 8) pow 2) pow 2
Proof
  gen_tac >> rewrite_tac[gclm_profile_def] >>
  qabbrev_tac `s = sqrt (3 / 8 : real)` >>
  `0 < s` by (qunabbrev_tac `s` >> MATCH_MP_TAC SQRT_POS_LT >> REAL_ARITH_TAC) >>
  `s pow 2 = 3 / 8`
    by (qunabbrev_tac `s` >> MATCH_MP_TAC SQRT_POW_2 >> REAL_ARITH_TAC) >>
  `3 * s / 8 = s pow 3`
    by (pop_assum mp_tac >> rpt (pop_assum kall_tac) >>
        RealField.REAL_FIELD_TAC) >>
  pop_assum SUBST1_TAC >> metis_tac[lrpow_pow_three_third]
QED

(* ------------------------------------------------------------------------- *)
(* Regularity and transport (GeneralizedCLM.isClassicalSolutionOn without    *)
(* the Biot-Savart law)                                                      *)
(* ------------------------------------------------------------------------- *)

val carat2_tac =
  rpt (FIRST ([conj_tac, FIRST_ASSUM MATCH_ACCEPT_TAC] @
              map MATCH_ACCEPT_TAC [carat2_const, carat2_fst, carat2_snd] @
              map HO_MATCH_MP_TAC [carat2_add, carat2_sub, carat2_mul,
                                   carat2_div, carat2_neg, carat2_pow]));

Theorem in_iio[local]:
  !t a : real. t IN {t | t < a} <=> t < a
Proof
  rw[]
QED

Theorem gclm_has_classical_regularity_on:
  !k b0 : real. 0 < k ==>
    has_classical_regularity_on (gclm_fields k b0)
      {t | t < 8 * b0 pow 3 / (3 * k)}
Proof
  rpt gen_tac >> strip_tac >>
  rewrite_tac[has_classical_regularity_on_def, in_iio] >> rpt strip_tac >>
  `0 < b0 pow 3 - 3 * k * t / 8` by metis_tac[gclm_cube_pos] >>
  (`0 < gclm_height k b0 t` by metis_tac[gclm_height_pos]) >| [
    `0 < x pow 2 + gclm_height k b0 t pow 2` by metis_tac[sum_sq_pos] >>
    `carat2 (\q. gclm_height k b0 (SND q)) (x, t)`
      by (MATCH_MP_TAC carat2_snd_compose >> rewrite_tac[SND] >>
          metis_tac[gclm_height_diffl]) >>
    `UNCURRY (gclm_fields k b0).vorticity =
     \q. -(2 * k * FST q) /
         (FST q pow 2 + gclm_height k b0 (SND q) pow 2) pow 2`
      by rw[FUN_EQ_THM, gclm_fields_vorticity, gclm_vorticity_def,
            UNCURRY_VAR] >>
    pop_assum SUBST1_TAC >> irule carat2_frechet >> carat2_tac >>
    BETA_TAC >> rewrite_tac[FST, SND] >> MATCH_MP_TAC POW_NZ >>
    qpat_x_assum `0 < x pow 2 + _` mp_tac >> REAL_ARITH_TAC,
    rewrite_tac[differentiable, gclm_fields_velocity] >>
    metis_tac[gclm_velocity_diffl]]
QED

Theorem gclm_satisfies_transport_equation_on:
  !k b0 : real. 0 < k ==>
    satisfies_transport_equation_on (1 / 2) (gclm_fields k b0)
      {t | t < 8 * b0 pow 3 / (3 * k)}
Proof
  rpt gen_tac >> strip_tac >>
  rewrite_tac[satisfies_transport_equation_on_def, in_iio,
              gclm_fields_vorticity, gclm_fields_velocity] >>
  rpt strip_tac >>
  `0 < b0 pow 3 - 3 * k * t / 8` by metis_tac[gclm_cube_pos] >>
  `0 < gclm_height k b0 t` by metis_tac[gclm_height_pos] >>
  `0 < x pow 2 + gclm_height k b0 t pow 2` by metis_tac[sum_sq_pos] >>
  drule_then (qspecl_then [`x`] assume_tac) gclm_vorticity_diffl >>
  drule_then (qspecl_then [`x`] assume_tac) gclm_velocity_diffl >>
  drule_then (qspecl_then [`x`] assume_tac) gclm_vorticity_space_diffl >>
  imp_res_tac lderiv_eq >>
  asm_rewrite_tac[gclm_vorticity_def, gclm_velocity_def] >>
  qabbrev_tac `b = gclm_height k b0 t` >>
  `b <> 0` by (qpat_x_assum `0 < b` mp_tac >> REAL_ARITH_TAC) >>
  `x pow 2 + b pow 2 <> 0`
    by (qpat_x_assum `0 < x pow 2 + _` mp_tac >> REAL_ARITH_TAC) >>
  qpat_x_assum `x pow 2 + _ <> 0` mp_tac >> qpat_x_assum `b <> 0` mp_tac >>
  rpt (pop_assum kall_tac) >> RealField.REAL_FIELD_TAC
QED

(* ------------------------------------------------------------------------- *)
(* The clauses of GeneralizedCLM.blowup about the data, the maximum, the     *)
(* velocity gradient at x0, the self-similar form and the level-0 solution   *)
(* ------------------------------------------------------------------------- *)

Theorem gclm_translate_vorticity_zero:
  !k b0 x0 x : real. 0 < b0 ==>
    (fields_translate (gclm_fields k b0) x0).vorticity x 0 =
    -(2 * k * (x - x0)) / ((x - x0) pow 2 + b0 pow 2) pow 2
Proof
  rw[fields_translate_vorticity, gclm_fields_vorticity, gclm_vorticity_def,
     gclm_height_zero]
QED

Theorem gclm_translate_velocity_center:
  !k b0 x0 t : real. (fields_translate (gclm_fields k b0) x0).velocity x0 t = 0
Proof
  rw[fields_translate_velocity, gclm_fields_velocity, gclm_velocity_def,
     REAL_SUB_REFL, REAL_MUL_RZERO, REAL_DIV_LZERO]
QED

Theorem gclm_translate_velocity_deriv_center:
  !k b0 x0 t : real. 0 < k /\ t < 8 * b0 pow 3 / (3 * k) ==>
    lderiv (\x. (fields_translate (gclm_fields k b0) x0).velocity x t) x0 =
    8 / 3 * ode_solution 2 (3 * k / (8 * b0 pow 3)) t
Proof
  rpt strip_tac >>
  `0 < b0 pow 3 - 3 * k * t / 8` by metis_tac[gclm_cube_pos] >>
  `0 < gclm_height k b0 t` by metis_tac[gclm_height_pos] >>
  `(\x. (fields_translate (gclm_fields k b0) x0).velocity x t) =
   (\x. (\y. gclm_velocity k b0 y t) (x - x0))`
    by rw[FUN_EQ_THM, fields_translate_velocity, gclm_fields_velocity] >>
  pop_assum SUBST1_TAC >> rewrite_tac[lderiv_comp_sub_const, REAL_SUB_REFL] >>
  drule_then (qspecl_then [`0`] assume_tac) gclm_velocity_diffl >>
  imp_res_tac lderiv_eq >> asm_rewrite_tac[] >>
  `ode_solution 2 (3 * k / (8 * b0 pow 3)) t =
   3 * k / (8 * gclm_height k b0 t pow 3)`
    by metis_tac[gclm_solution_two_eq] >>
  pop_assum SUBST1_TAC >> qabbrev_tac `b = gclm_height k b0 t` >>
  `b <> 0` by (qpat_x_assum `0 < b` mp_tac >> REAL_ARITH_TAC) >>
  pop_assum mp_tac >> rpt (pop_assum kall_tac) >> RealField.REAL_FIELD_TAC
QED

Theorem image_translate[local]:
  !f : real -> real x0. IMAGE (\x. f (x - x0)) UNIV = IMAGE f UNIV
Proof
  rw[EXTENSION, IN_IMAGE] >> eq_tac >> strip_tac
  >- (qexists_tac `x' - x0` >> asm_rewrite_tac[]) >>
  qexists_tac `x' + x0` >>
  asm_rewrite_tac[REAL_ARITH ``!a b : real. a + b - b = a``]
QED

Theorem gclm_translate_is_greatest_abs_vorticity:
  !k b0 x0 t : real. 0 < k /\ t < 8 * b0 pow 3 / (3 * k) ==>
    is_greatest
      (IMAGE (\x. abs ((fields_translate (gclm_fields k b0) x0).vorticity x t))
             UNIV)
      (sqrt 3 * ode_solution 2 (3 * k / (8 * b0 pow 3)) t)
Proof
  rpt strip_tac >>
  `0 < b0 pow 3 - 3 * k * t / 8` by metis_tac[gclm_cube_pos] >>
  `0 < gclm_height k b0 t` by metis_tac[gclm_height_pos] >>
  `ode_solution 2 (3 * k / (8 * b0 pow 3)) t =
   3 * k / (8 * gclm_height k b0 t pow 3)`
    by metis_tac[gclm_solution_two_eq] >>
  pop_assum SUBST1_TAC >>
  `(\x. abs ((fields_translate (gclm_fields k b0) x0).vorticity x t)) =
   (\x. (\x. abs (gclm_vorticity k b0 x t)) (x - x0))`
    by rw[FUN_EQ_THM, fields_translate_vorticity, gclm_fields_vorticity] >>
  pop_assum SUBST1_TAC >> rewrite_tac[image_translate] >>
  MATCH_MP_TAC gclm_is_greatest_abs_vorticity >> asm_rewrite_tac[]
QED

Theorem gclm_translate_vorticity_eq_profile:
  !k b0 x0 t x : real. 0 < k /\ t < 8 * b0 pow 3 / (3 * k) ==>
    (fields_translate (gclm_fields k b0) x0).vorticity x t =
    inv (8 * b0 pow 3 / (3 * k) - t) *
    gclm_profile k ((x - x0) / lrpow (8 * b0 pow 3 / (3 * k) - t) (1 / 3))
Proof
  rpt strip_tac >>
  rewrite_tac[fields_translate_vorticity, gclm_fields_vorticity] >>
  MATCH_MP_TAC gclm_vorticity_eq_profile >> asm_rewrite_tac[]
QED

Theorem gclm_blow_up_time:
  !k b0 : real.
    8 * b0 pow 3 / (3 * k) = ode_blow_up_time 2 (3 * k / (8 * b0 pow 3))
Proof
  rewrite_tac[ode_blow_up_time_two, REAL_INV_DIV', real_div, REAL_INV_MUL',
              REAL_MUL_ASSOC] >>
  REAL_ARITH_TAC
QED

Theorem gclm_tendsto_ode_solution:
  !k b0 : real.
    tendsto_left_at_top (ode_solution 2 (3 * k / (8 * b0 pow 3)))
                        (8 * b0 pow 3 / (3 * k))
Proof
  rewrite_tac[gclm_blow_up_time] >> rpt gen_tac >>
  MATCH_MP_TAC tendsto_ode_solution >> REAL_ARITH_TAC
QED

val _ = export_theory ();

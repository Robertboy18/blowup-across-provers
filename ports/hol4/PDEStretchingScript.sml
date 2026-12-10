(* ========================================================================= *)
(* Level 3 of BlowupZoo, the vortex stretching model w_t = (H w) w of        *)
(* Constantin, Lax and Majda: the explicit fields and their properties that  *)
(* do not involve the Hilbert transform.                                     *)
(*                                                                           *)
(* Ports of Stretching.height, vorticity, velocity, fields, height_pos,      *)
(* hasDerivAt_velocity, hasDerivAt_vorticity, solution_two_eq and            *)
(* isGreatest_abs_vorticity (Stretching/Blowup.lean), with the regularity    *)
(* and transport parts of Stretching.isClassicalSolutionOn. HasDerivAt f f' x *)
(* is (f diffl f') x and Set.range f is IMAGE f UNIV.                        *)
(* ========================================================================= *)

open HolKernel Parse boolLib bossLib;
open realTheory realLib transcTheory limTheory pairTheory pred_setTheory
     PDECalculusTheory PDENonlinearHeatTheory PDEDeGregorioTheory;

val _ = new_theory "PDEStretching";

(* Stretching.height A c t = c - A t / 2, the height of the pole of          *)
(* -i A / (x - i (c - A t / 2)) above the real line.                         *)
Definition stretching_height_def:
  stretching_height (A : real) (c : real) (t : real) = c - A * t / 2
End

(* Stretching.vorticity A c x t = -(A x) / (x^2 + b^2), b the height.       *)
Definition stretching_vorticity_def:
  stretching_vorticity (A : real) (c : real) (x : real) (t : real) =
    -(A * x) / (x pow 2 + stretching_height A c t pow 2)
End

(* Stretching.velocity A c x t = A arctan (x / b), b the height.             *)
Definition stretching_velocity_def:
  stretching_velocity (A : real) (c : real) (x : real) (t : real) =
    A * atn (x / stretching_height A c t)
End

(* Stretching.fields A c = <vorticity A c, velocity A c>.                    *)
Definition stretching_fields_def:
  stretching_fields (A : real) (c : real) =
    <| vorticity := stretching_vorticity A c;
       velocity := stretching_velocity A c |>
End

Theorem stretching_fields_vorticity:
  !A c. (stretching_fields A c).vorticity = stretching_vorticity A c
Proof
  rw[stretching_fields_def]
QED

Theorem stretching_fields_velocity:
  !A c. (stretching_fields A c).velocity = stretching_velocity A c
Proof
  rw[stretching_fields_def]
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
(* The height and the derivatives                                            *)
(* ------------------------------------------------------------------------- *)

(* Stretching.height_pos.                                                    *)
Theorem stretching_height_pos:
  !A c t. 0 < A /\ t < 2 * c / A ==> 0 < stretching_height A c t
Proof
  rpt strip_tac >> rewrite_tac[stretching_height_def] >>
  `t * A < 2 * c` by metis_tac[REAL_LT_RDIV_EQ] >>
  pop_assum mp_tac >> REAL_ARITH_TAC
QED

(* Stretching.hasDerivAt_velocity: u_x = A b / (x^2 + b^2).                  *)
Theorem stretching_velocity_diffl:
  !A c x t. 0 < stretching_height A c t ==>
    ((\y. stretching_velocity A c y t) diffl
       (A * stretching_height A c t /
        (x pow 2 + stretching_height A c t pow 2))) x
Proof
  rpt strip_tac >> qabbrev_tac `b = stretching_height A c t` >>
  `b <> 0` by (qpat_x_assum `0 < b` mp_tac >> REAL_ARITH_TAC) >>
  `0 < x pow 2 + b pow 2` by metis_tac[sum_sq_pos] >>
  `x pow 2 + b pow 2 <> 0` by (pop_assum mp_tac >> REAL_ARITH_TAC) >>
  `0 < 1 + (x / b) pow 2`
    by (`0 <= (x / b) pow 2` by rewrite_tac[REAL_LE_POW2] >>
        pop_assum mp_tac >> REAL_ARITH_TAC) >>
  `1 + (x / b) pow 2 <> 0` by (pop_assum mp_tac >> REAL_ARITH_TAC) >>
  `(\y. stretching_velocity A c y t) = (\y. A * atn (y / b))`
    by rw[FUN_EQ_THM, stretching_velocity_def, Abbr `b`] >>
  pop_assum SUBST1_TAC >> diffl_conv_tac >> asm_rewrite_tac[] >>
  rewrite_tac[REAL_MUL_LZERO, REAL_ADD_LID, REAL_MUL_LID, REAL_SUB_RZERO] >>
  qpat_x_assum `1 + _ <> 0` mp_tac >> qpat_x_assum `x pow 2 + _ <> 0` mp_tac >>
  qpat_x_assum `b <> 0` mp_tac >> rpt (pop_assum kall_tac) >>
  RealField.REAL_FIELD_TAC
QED

(* Stretching.hasDerivAt_vorticity: w_t = -(A^2 x b) / (x^2 + b^2)^2.        *)
Theorem stretching_vorticity_diffl:
  !A c x t. 0 < stretching_height A c t ==>
    ((stretching_vorticity A c x) diffl
       (-(A pow 2 * x * stretching_height A c t) /
        (x pow 2 + stretching_height A c t pow 2) pow 2)) t
Proof
  rpt strip_tac >>
  `0 < x pow 2 + stretching_height A c t pow 2` by metis_tac[sum_sq_pos] >>
  `stretching_vorticity A c x =
   \t. -(A * x) / (x pow 2 + (c - A * t / 2) pow 2)`
    by rw[FUN_EQ_THM, stretching_vorticity_def, stretching_height_def] >>
  pop_assum SUBST1_TAC >>
  qpat_x_assum `0 < _ + _` mp_tac >>
  rewrite_tac[stretching_height_def] >> strip_tac >>
  `x pow 2 + (c - A * t / 2) pow 2 <> 0`
    by (pop_assum mp_tac >> REAL_ARITH_TAC) >>
  diffl_conv_tac >> conj_tac
  >- (asm_rewrite_tac[] >> REAL_ARITH_TAC) >>
  CONV_TAC reduceLib.REDUCE_CONV >>
  pop_assum mp_tac >> RealField.REAL_FIELD_TAC
QED

(* ------------------------------------------------------------------------- *)
(* The maximum of |w| and the level-0 solution                               *)
(* ------------------------------------------------------------------------- *)

(* Stretching.solution_two_eq: w = odeSolution 2 (A / (2 c)) is A / (2 b).   *)
Theorem stretching_solution_two_eq:
  !A c. 0 < A /\ 0 < c ==>
    !t. ode_solution 2 (A / (2 * c)) t = A / (2 * stretching_height A c t)
Proof
  rpt strip_tac >> rewrite_tac[ode_solution_two, stretching_height_def] >>
  `A <> 0 /\ c <> 0`
    by (ntac 2 (pop_assum mp_tac) >> REAL_ARITH_TAC) >>
  Cases_on `c - A * t / 2 = 0`
  >- (`inv (A / (2 * c)) - t = 0`
        by (pop_assum mp_tac >> ntac 2 (pop_assum mp_tac) >>
            rpt (pop_assum kall_tac) >> RealField.REAL_FIELD_TAC) >>
      pop_assum SUBST1_TAC >> pop_assum SUBST1_TAC >>
      rewrite_tac[REAL_INV_0, REAL_MUL_RZERO, real_div]) >>
  ntac 3 (pop_assum mp_tac) >> rpt (pop_assum kall_tac) >>
  RealField.REAL_FIELD_TAC
QED

(* Stretching.isGreatest_abs_vorticity: max |w (., t)| = A / (2 b), at x = b. *)
Theorem stretching_is_greatest_abs_vorticity:
  !A c t. 0 < stretching_height A c t /\ 0 < A ==>
    is_greatest (IMAGE (\x. abs (stretching_vorticity A c x t)) UNIV)
                (A / (2 * stretching_height A c t))
Proof
  rpt strip_tac >> rewrite_tac[stretching_vorticity_def] >>
  qabbrev_tac `b = stretching_height A c t` >>
  `b <> 0` by (qpat_x_assum `0 < b` mp_tac >> REAL_ARITH_TAC) >>
  `0 < A / (2 * b)`
    by (MATCH_MP_TAC REAL_LT_DIV >> asm_rewrite_tac[] >>
        qpat_x_assum `0 < b` mp_tac >> REAL_ARITH_TAC) >>
  rewrite_tac[is_greatest_def, IN_IMAGE, IN_UNIV] >> BETA_TAC >> conj_tac
  >- (qexists_tac `b` >>
      `-(A * b) / (b pow 2 + b pow 2) = -(A / (2 * b))`
        by (qpat_x_assum `b <> 0` mp_tac >> RealField.REAL_FIELD_TAC) >>
      pop_assum SUBST1_TAC >> rewrite_tac[ABS_NEG] >>
      `0 <= A / (2 * b)` by (pop_assum mp_tac >> REAL_ARITH_TAC) >>
      metis_tac[ABS_REFL]) >>
  rpt strip_tac >> pop_assum SUBST1_TAC >>
  qabbrev_tac `u = abs x` >>
  `0 <= u` by rw[Abbr `u`, ABS_POS] >>
  `x pow 2 = u pow 2` by rw[Abbr `u`, REAL_POW2_ABS] >>
  `0 < u pow 2 + b pow 2` by metis_tac[sum_sq_pos] >>
  `u pow 2 + b pow 2 <> 0` by (pop_assum mp_tac >> REAL_ARITH_TAC) >>
  `abs (-(A * x) / (x pow 2 + b pow 2)) = A * u / (u pow 2 + b pow 2)`
    by (asm_rewrite_tac[] >>
        `-(A * x) / (u pow 2 + b pow 2) = -(A * x / (u pow 2 + b pow 2))`
          by rewrite_tac[real_div, REAL_MUL_LNEG] >>
        pop_assum SUBST1_TAC >> rewrite_tac[ABS_NEG] >>
        `abs (A * x / (u pow 2 + b pow 2)) =
         abs (A * x) / abs (u pow 2 + b pow 2)` by metis_tac[ABS_DIV] >>
        pop_assum SUBST1_TAC >>
        `abs (u pow 2 + b pow 2) = u pow 2 + b pow 2`
          by (qpat_x_assum `0 < u pow 2 + _` mp_tac >> rewrite_tac[ABS_REFL] >>
              REAL_ARITH_TAC) >>
        `abs (A * x) = A * u`
          by (rw[ABS_MUL, Abbr `u`] >> rewrite_tac[ABS_REFL] >>
              qpat_x_assum `0 < A` mp_tac >> REAL_ARITH_TAC) >>
        asm_rewrite_tac[]) >>
  pop_assum SUBST1_TAC >>
  `A / (2 * b) - A * u / (u pow 2 + b pow 2) =
   A / (2 * b) * (u - b) pow 2 / (u pow 2 + b pow 2)`
    by (qpat_x_assum `u pow 2 + _ <> 0` mp_tac >>
        qpat_x_assum `b <> 0` mp_tac >> RealField.REAL_FIELD_TAC) >>
  `0 <= A / (2 * b) * (u - b) pow 2 / (u pow 2 + b pow 2)`
    by (MATCH_MP_TAC REAL_LE_DIV >> conj_tac
        >- (MATCH_MP_TAC REAL_LE_MUL >> rewrite_tac[REAL_LE_POW2] >>
            qpat_x_assum `0 < A / _` mp_tac >> REAL_ARITH_TAC) >>
        qpat_x_assum `0 < u pow 2 + _` mp_tac >> REAL_ARITH_TAC) >>
  ntac 2 (pop_assum mp_tac) >> REAL_ARITH_TAC
QED

(* ------------------------------------------------------------------------- *)
(* The clauses of Stretching.blowup about the data                           *)
(* ------------------------------------------------------------------------- *)

Theorem stretching_vorticity_zero:
  !A c x. (stretching_fields A c).vorticity x 0 =
          -(A * x) / (x pow 2 + c pow 2)
Proof
  rw[stretching_fields_def, stretching_vorticity_def, stretching_height_def]
QED

Theorem atn_zero[local]:
  atn 0 = 0
Proof
  `-(pi / 2) < 0 /\ 0 < pi / 2` by (mp_tac PI2_BOUNDS >> REAL_ARITH_TAC) >>
  metis_tac[TAN_ATN, TAN_0]
QED

Theorem stretching_velocity_origin:
  !A c t. (stretching_fields A c).velocity 0 t = 0
Proof
  rw[stretching_fields_def, stretching_velocity_def, REAL_DIV_LZERO, atn_zero]
QED

Theorem stretching_velocity_bound:
  !A c x t. 0 < A ==>
    abs ((stretching_fields A c).velocity x t) <= A * (pi / 2)
Proof
  rpt strip_tac >>
  rewrite_tac[stretching_fields_velocity, stretching_velocity_def, ABS_MUL] >>
  `abs A = A` by (rewrite_tac[ABS_REFL] >> pop_assum mp_tac >> REAL_ARITH_TAC) >>
  pop_assum SUBST1_TAC >> MATCH_MP_TAC REAL_LE_LMUL_IMP >> conj_tac
  >- (pop_assum mp_tac >> REAL_ARITH_TAC) >>
  qspec_then `x / stretching_height A c t` strip_assume_tac ATN_BOUNDS >>
  rewrite_tac[ABS_BOUNDS] >> ntac 2 (pop_assum mp_tac) >> REAL_ARITH_TAC
QED

(* ------------------------------------------------------------------------- *)
(* Regularity and transport (Stretching.isClassicalSolutionOn without the    *)
(* Biot-Savart law)                                                          *)
(* ------------------------------------------------------------------------- *)

val carat2_tac =
  rpt (FIRST ([conj_tac] @
              map MATCH_ACCEPT_TAC [carat2_const, carat2_fst, carat2_snd] @
              map HO_MATCH_MP_TAC [carat2_add, carat2_sub, carat2_mul,
                                   carat2_div, carat2_neg, carat2_pow]));

Theorem in_ico[local]:
  !t a b : real. t IN {t | a <= t /\ t < b} <=> a <= t /\ t < b
Proof
  rw[]
QED

Theorem stretching_has_classical_regularity_on:
  !A c. 0 < A ==>
    has_classical_regularity_on (stretching_fields A c)
      {t | 0 <= t /\ t < 2 * c / A}
Proof
  rpt gen_tac >> strip_tac >>
  rewrite_tac[has_classical_regularity_on_def, in_ico] >> rpt strip_tac >>
  (`0 < stretching_height A c t` by metis_tac[stretching_height_pos]) >| [
    `0 < x pow 2 + stretching_height A c t pow 2` by metis_tac[sum_sq_pos] >>
    pop_assum mp_tac >> rewrite_tac[stretching_height_def] >> strip_tac >>
    `UNCURRY (stretching_fields A c).vorticity =
     \q. -(A * FST q) / (FST q pow 2 + (c - A * SND q / 2) pow 2)`
      by rw[FUN_EQ_THM, stretching_fields_vorticity, stretching_vorticity_def,
            stretching_height_def, UNCURRY_VAR] >>
    pop_assum SUBST1_TAC >> irule carat2_frechet >> carat2_tac >>
    BETA_TAC >> rewrite_tac[FST, SND] >>
    qpat_x_assum `0 < x pow 2 + _` mp_tac >> REAL_ARITH_TAC,
    rewrite_tac[differentiable, stretching_fields_velocity] >>
    metis_tac[stretching_velocity_diffl]]
QED

Theorem stretching_satisfies_transport_equation_on:
  !A c. 0 < A ==>
    satisfies_transport_equation_on 0 (stretching_fields A c)
      {t | 0 <= t /\ t < 2 * c / A}
Proof
  rpt gen_tac >> strip_tac >>
  rewrite_tac[satisfies_transport_equation_on_def, in_ico,
              stretching_fields_vorticity, stretching_fields_velocity] >>
  rpt strip_tac >>
  `0 < stretching_height A c t` by metis_tac[stretching_height_pos] >>
  `0 < x pow 2 + stretching_height A c t pow 2` by metis_tac[sum_sq_pos] >>
  drule_then (qspecl_then [`x`] assume_tac) stretching_vorticity_diffl >>
  drule_then (qspecl_then [`x`] assume_tac) stretching_velocity_diffl >>
  imp_res_tac lderiv_eq >>
  asm_rewrite_tac[stretching_vorticity_def, REAL_MUL_LZERO, REAL_ADD_RID] >>
  qabbrev_tac `b = stretching_height A c t` >>
  `x pow 2 + b pow 2 <> 0`
    by (qpat_x_assum `0 < x pow 2 + _` mp_tac >> REAL_ARITH_TAC) >>
  pop_assum mp_tac >> rpt (pop_assum kall_tac) >>
  RealField.REAL_FIELD_TAC
QED

val _ = export_theory ();

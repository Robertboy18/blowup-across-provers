(* ========================================================================= *)
(* The spatially constant blowup solution of u_t = Delta u + u^p and the     *)
(* solution of the ODE u' = u^p, as used by the two blowup theorems.         *)
(*                                                                           *)
(* Ports of LeanPDE's constantBlowUp, tendsto_constantBlowUp_atTop,          *)
(* odeBlowUpTime, odeSolution, tendsto_odeSolution, odeBlowUpTime_two and    *)
(* odeSolution_two (PDE/Solution/Singularity/FiniteTime/NonlinearHeat/       *)
(* ConstantBlowUp.lean). Lean's T is Tmax here: T is the constant true.      *)
(* ========================================================================= *)

open HolKernel Parse boolLib bossLib;
open realTheory realLib PDECalculusTheory;

val _ = new_theory "PDENonlinearHeat";

(* constantBlowUp p T x t = ((p - 1) * (T - t)) ^ (-1 / (p - 1)). In Lean    *)
(* the point x ranges over R^n and is unused; here it ranges over any type.  *)
Definition constant_blow_up_def:
  constant_blow_up (p : real) (Tmax : real) (x : 'a) (t : real) =
    lrpow ((p - 1) * (Tmax - t)) (-1 / (p - 1))
End

(* odeBlowUpTime p u0 = u0 ^ (1 - p) / (p - 1).                              *)
Definition ode_blow_up_time_def:
  ode_blow_up_time (p : real) (u0 : real) = lrpow u0 (1 - p) / (p - 1)
End

(* odeSolution p u0 t = ((p - 1) * (odeBlowUpTime p u0 - t)) ^ (-1 / (p - 1)). *)
Definition ode_solution_def:
  ode_solution (p : real) (u0 : real) (t : real) =
    lrpow ((p - 1) * (ode_blow_up_time p u0 - t)) (-1 / (p - 1))
End

Theorem tendsto_left_at_top_lrpow[local]:
  !p a. 1 < p ==>
        tendsto_left_at_top (\t. lrpow ((p - 1) * (a - t)) (-1 / (p - 1))) a
Proof
  rewrite_tac[tendsto_left_at_top_def] >> BETA_TAC >> rpt strip_tac >>
  `0 < p - 1` by (pop_assum mp_tac >> REAL_ARITH_TAC) >>
  `-1 / (p - 1) = -inv (p - 1)`
    by rewrite_tac[real_div, REAL_MUL_LNEG, REAL_MUL_LID] >>
  `-1 / (p - 1) < 0`
    by (pop_assum SUBST1_TAC >> rewrite_tac[REAL_NEG_LT0] >>
        irule REAL_INV_POS >> asm_rewrite_tac[]) >>
  drule lrpow_neg_large >> disch_then (qspec_then `B` strip_assume_tac) >>
  qexists_tac `a - d / (p - 1)` >> conj_tac
  >- (`0 < d / (p - 1)` by (irule REAL_LT_DIV >> asm_rewrite_tac[]) >>
      pop_assum mp_tac >> REAL_ARITH_TAC) >>
  rpt strip_tac >>
  `0 < (p - 1) * (a - t)`
    by (irule REAL_LT_MUL >> asm_rewrite_tac[REAL_SUB_LT]) >>
  `a - t < d / (p - 1)`
    by (qpat_x_assum `a - _ < t` mp_tac >> REAL_ARITH_TAC) >>
  `(a - t) * (p - 1) < d` by metis_tac[REAL_LT_RDIV_EQ] >>
  `(p - 1) * (a - t) < d` by metis_tac[REAL_MUL_COMM] >>
  metis_tac[]
QED

(* tendsto_constantBlowUp_atTop.                                             *)
Theorem tendsto_constant_blow_up_at_top:
  !p Tmax (x : 'a). 1 < p ==>
    tendsto_left_at_top (\t. constant_blow_up p Tmax x t) Tmax
Proof
  rpt strip_tac >> rewrite_tac[constant_blow_up_def] >>
  irule tendsto_left_at_top_lrpow >> asm_rewrite_tac[]
QED

(* tendsto_odeSolution.                                                      *)
Theorem tendsto_ode_solution:
  !p u0. 1 < p ==>
    tendsto_left_at_top (ode_solution p u0) (ode_blow_up_time p u0)
Proof
  rpt strip_tac >>
  `ode_solution p u0 =
   \t. lrpow ((p - 1) * (ode_blow_up_time p u0 - t)) (-1 / (p - 1))`
    by (rewrite_tac[FUN_EQ_THM, ode_solution_def] >> BETA_TAC >>
        rewrite_tac[]) >>
  pop_assum SUBST1_TAC >> irule tendsto_left_at_top_lrpow >>
  asm_rewrite_tac[]
QED

(* odeBlowUpTime_two.                                                        *)
Theorem ode_blow_up_time_two:
  !u0. ode_blow_up_time 2 u0 = inv u0
Proof
  rewrite_tac[ode_blow_up_time_def, REAL_ARITH ``1 - 2 = -1:real``,
              REAL_ARITH ``2 - 1 = 1:real``, lrpow_neg_one, REAL_OVER1]
QED

(* odeSolution_two.                                                          *)
Theorem ode_solution_two:
  !u0 t. ode_solution 2 u0 t = inv (inv u0 - t)
Proof
  rewrite_tac[ode_solution_def, ode_blow_up_time_two,
              REAL_ARITH ``2 - 1 = 1:real``, REAL_OVER1, REAL_MUL_LID,
              lrpow_neg_one]
QED

val _ = export_theory ();

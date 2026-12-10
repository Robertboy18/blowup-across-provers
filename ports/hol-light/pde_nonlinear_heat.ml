(* ========================================================================= *)
(* The spatially constant blowup of the nonlinear heat equation and the ODE  *)
(* u' = u^p (PDEAtlas                                                        *)
(* PDE/Solution/Singularity/FiniteTime/NonlinearHeat/ConstantBlowUp.lean).   *)
(*                                                                           *)
(* Lean's x : R^n (EuclideanSpace R (Fin n)) is x:real^N here; the formulas  *)
(* do not depend on x.                                                       *)
(* ========================================================================= *)

needs "Multivariate/realanalysis.ml";;

(* NonlinearHeat.constantBlowUp p T x t = ((p - 1) * (T - t)) ^ (-1 / (p - 1)). *)
let constant_blowup = new_definition
 `constant_blowup (p:real) (Tb:real) (x:real^N) (t:real) =
    lean_rpow ((p - &1) * (Tb - t)) (-- &1 / (p - &1))`;;

(* NonlinearHeat.odeBlowUpTime p u0 = u0 ^ (1 - p) / (p - 1). *)
let ode_blowup_time = new_definition
 `ode_blowup_time (p:real) (u0:real) = lean_rpow u0 (&1 - p) / (p - &1)`;;

(* NonlinearHeat.odeSolution p u0 t =                                        *)
(*   ((p - 1) * (odeBlowUpTime p u0 - t)) ^ (-1 / (p - 1)).                  *)
let ode_solution = new_definition
 `ode_solution (p:real) (u0:real) (t:real) =
    lean_rpow ((p - &1) * (ode_blowup_time p u0 - t)) (-- &1 / (p - &1))`;;

(* NonlinearHeat.odeBlowUpTime_two. *)
let ODE_BLOWUP_TIME_TWO = prove
 (`!u0. ode_blowup_time (&2) u0 = inv u0`,
  GEN_TAC THEN REWRITE_TAC[ode_blowup_time] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  REWRITE_TAC[LEAN_RPOW_NEG_ONE; REAL_DIV_1]);;

(* NonlinearHeat.odeSolution_two. *)
let ODE_SOLUTION_TWO = prove
 (`!u0 t. ode_solution (&2) u0 t = inv(inv u0 - t)`,
  REWRITE_TAC[ode_solution; ODE_BLOWUP_TIME_TWO] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  REWRITE_TAC[LEAN_RPOW_NEG_ONE; REAL_MUL_LID]);;

let TENDSTO_CONSTANT_BLOWUP_LEMMA = prove
 (`!a c q. &0 < q /\ a < --(q * c) ==> c < a * (-- &1 / q)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `a * (-- &1 / q) = --a / q` SUBST1_TAC THENL
   [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
    ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN ASM_REAL_ARITH_TAC]);;

(* NonlinearHeat.tendsto_constantBlowUp_atTop: for p > 1, given b, take      *)
(* B = |b| + 1; when 0 < T - t < exp(-(p - 1) log B) / (p - 1) the base      *)
(* u = (p - 1)(T - t) has log u < -(p - 1) log B, so                         *)
(* u ^ (-1/(p - 1)) = exp(-log u / (p - 1)) > exp(log B) = B > b.            *)
let TENDSTO_CONSTANT_BLOWUP_AT_TOP = prove
 (`!p. &1 < p
       ==> !Tb (x:real^N).
             tendsto_at_top (\t. constant_blowup p Tb x t)
                            (atreal Tb within {t | t < Tb})`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tendsto_at_top; constant_blowup; EVENTUALLY_WITHINREAL;
              IN_ELIM_THM] THEN
  X_GEN_TAC `b:real` THEN
  SUBGOAL_THEN `&0 < abs b + &1 /\ b < abs b + &1` STRIP_ASSUME_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < p - &1` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `exp(--((p - &1) * log(abs b + &1))) / (p - &1)` THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_EXP_POS_LT] THEN
  X_GEN_TAC `t:real` THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < (p - &1) * (Tb - t)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(p - &1) * (Tb - t) < exp(--((p - &1) * log(abs b + &1)))`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `abs(t - Tb) < exp(--((p - &1) * log(abs b + &1))) / (p - &1)` THEN
    ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN
    SUBGOAL_THEN `abs(t - Tb) = Tb - t` SUBST1_TAC THENL
     [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LEAN_RPOW_POS] THEN
  MATCH_MP_TAC REAL_LT_IMP_LE THEN
  MATCH_MP_TAC REAL_LT_TRANS THEN EXISTS_TAC `abs b + &1` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `abs b + &1 = exp(log(abs b + &1))`
   (fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC EXP_LOG THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_EXP_MONO_LT] THEN
  MATCH_MP_TAC TENDSTO_CONSTANT_BLOWUP_LEMMA THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LTE_TRANS THEN
  EXISTS_TAC `log(exp(--((p - &1) * log(abs b + &1))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC LOG_MONO_LT_IMP THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[LOG_EXP; REAL_LE_REFL]]);;

(* NonlinearHeat.tendsto_odeSolution: odeSolution p u0 is constantBlowUp at  *)
(* T = odeBlowUpTime p u0 (Lean takes n = 0 and x = 0).                      *)
let TENDSTO_ODE_SOLUTION = prove
 (`!p u0. &1 < p
          ==> tendsto_at_top (ode_solution p u0)
                (atreal (ode_blowup_time p u0) within
                 {t | t < ode_blowup_time p u0})`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ode_solution p u0 =
    (\t. constant_blowup p (ode_blowup_time p u0) (vec 0:real^1) t)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ode_solution; constant_blowup];
    ASM_SIMP_TAC[TENDSTO_CONSTANT_BLOWUP_AT_TOP]]);;

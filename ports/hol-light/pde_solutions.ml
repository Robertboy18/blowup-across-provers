(* ========================================================================= *)
(* The Biot-Savart law u_x = H w for the explicit blowups (BlowupZoo         *)
(* Stretching/Blowup.lean and GeneralizedCLM/Blowup.lean), from the Poisson  *)
(* pairs of pde_poisson.ml and the Hilbert-pair facts of pde_l2_ops.ml; the  *)
(* statements Stretching.isClassicalSolutionOn and                           *)
(* GeneralizedCLM.isClassicalSolutionOn; and the translates of classical     *)
(* solutions. Uses pde_degregorio.ml, pde_stretching.ml and pde_gclm.ml.     *)
(* ========================================================================= *)

needs "Multivariate/realanalysis.ml";;

(* ------------------------------------------------------------------------- *)
(* The Biot-Savart law.                                                      *)
(* ------------------------------------------------------------------------- *)

(* Stretching.isHilbertPair. *)
let STRETCHING_IS_HILBERT_PAIR = prove
 (`!A c t.
     &0 < stretching_height A c t
     ==> is_hilbert_pair (\x. stretching_vorticity A c x t)
                         (lean_deriv (\x. stretching_velocity A c x t))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `stretching_height A c t` IS_HILBERT_PAIR_POISSON) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP IS_HILBERT_PAIR_ROTATE) THEN
  DISCH_THEN(MP_TAC o SPEC `--A` o MATCH_MP IS_HILBERT_PAIR_CONST_MUL) THEN
  MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:real` THEN
  ASM_SIMP_TAC[STRETCHING_DERIV_VELOCITY; stretching_vorticity] THEN
  MP_TAC(SPECL [`x:real`; `stretching_height A c t`] SUM_SQUARES_NZ) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC REAL_FIELD);;

(* GeneralizedCLM.isHilbertPair. *)
let GCLM_IS_HILBERT_PAIR = prove
 (`!K b0 t.
     &0 < gclm_height K b0 t
     ==> is_hilbert_pair (\x. gclm_vorticity K b0 x t)
                         (lean_deriv (\x. gclm_velocity K b0 x t))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GCLM_VORTICITY_EQ_DERIV_POISSON; GCLM_DERIV_VELOCITY_FUN] THEN
  MP_TAC(SPEC `gclm_height K b0 t` IS_HILBERT_PAIR_DERIV_POISSON) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `K / gclm_height K b0 t` o
             MATCH_MP IS_HILBERT_PAIR_CONST_MUL) THEN
  REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Classical solutions.                                                      *)
(* ------------------------------------------------------------------------- *)

(* Stretching.isClassicalSolutionOn. *)
let STRETCHING_IS_CLASSICAL_SOLUTION_ON = prove
 (`!A c. &0 < A
         ==> is_classical_solution_on (&0) (stretching_fields A c)
               {t | &0 <= t /\ t < (&2 * c) / A}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[is_classical_solution_on] THEN
  ASM_SIMP_TAC[STRETCHING_HAS_CLASSICAL_REGULARITY_ON;
               STRETCHING_SATISFIES_TRANSPORT_EQUATION_ON] THEN
  REWRITE_TAC[satisfies_biot_savart_on; stretching_fields;
              degregorio_vorticity; degregorio_velocity; IN_ELIM_THM] THEN
  X_GEN_TAC `t:real` THEN STRIP_TAC THEN
  MATCH_MP_TAC STRETCHING_IS_HILBERT_PAIR THEN
  MATCH_MP_TAC STRETCHING_HEIGHT_POS THEN ASM_REWRITE_TAC[]);;

(* GeneralizedCLM.isClassicalSolutionOn. *)
let GCLM_IS_CLASSICAL_SOLUTION_ON = prove
 (`!K b0. &0 < K
          ==> is_classical_solution_on (&1 / &2) (gclm_fields K b0)
                {t | t < (&8 * b0 pow 3) / (&3 * K)}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[is_classical_solution_on] THEN
  ASM_SIMP_TAC[GCLM_HAS_CLASSICAL_REGULARITY_ON;
               GCLM_SATISFIES_TRANSPORT_EQUATION_ON] THEN
  REWRITE_TAC[satisfies_biot_savart_on; gclm_fields;
              degregorio_vorticity; degregorio_velocity; IN_ELIM_THM] THEN
  X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  MATCH_MP_TAC GCLM_IS_HILBERT_PAIR THEN
  MATCH_MP_TAC GCLM_HEIGHT_POS THEN
  MATCH_MP_TAC GCLM_CUBE_POS THEN ASM_REWRITE_TAC[]);;

(* DeGregorio.IsClassicalSolutionOn.translate. *)
let IS_CLASSICAL_SOLUTION_ON_TRANSLATE = prove
 (`!a fields times.
     is_classical_solution_on a fields times
     ==> !x0. is_classical_solution_on a (degregorio_translate fields x0)
                                       times`,
  REPEAT GEN_TAC THEN REWRITE_TAC[is_classical_solution_on] THEN
  STRIP_TAC THEN X_GEN_TAC `x0:real` THEN
  ASM_SIMP_TAC[HAS_CLASSICAL_REGULARITY_ON_TRANSLATE;
               SATISFIES_TRANSPORT_EQUATION_ON_TRANSLATE] THEN
  UNDISCH_TAC `satisfies_biot_savart_on fields times` THEN
  REWRITE_TAC[satisfies_biot_savart_on; DEGREGORIO_TRANSLATE] THEN
  DISCH_TAC THEN X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `lean_deriv (\x. degregorio_velocity fields (x - x0) t) =
    (\x. lean_deriv (\y. degregorio_velocity fields y t) (x - x0))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:real` THEN
    REWRITE_TAC[BETA_RULE(ISPECL [`\y. degregorio_velocity fields y t`;
                                  `x0:real`; `x:real`] LEAN_DERIV_SHIFT)];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `x0:real` o MATCH_MP IS_HILBERT_PAIR_TRANSLATE) THEN
  REWRITE_TAC[]);;

(* GeneralizedCLM.isClassicalSolutionOn_translate. *)
let GCLM_IS_CLASSICAL_SOLUTION_ON_TRANSLATE = prove
 (`!K b0. &0 < K
          ==> !x0. is_classical_solution_on (&1 / &2)
                     (degregorio_translate (gclm_fields K b0) x0)
                     {t | t < (&8 * b0 pow 3) / (&3 * K)}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC IS_CLASSICAL_SOLUTION_ON_TRANSLATE THEN
  MATCH_MP_TAC GCLM_IS_CLASSICAL_SOLUTION_ON THEN ASM_REWRITE_TAC[]);;

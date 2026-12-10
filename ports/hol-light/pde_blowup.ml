(* ========================================================================= *)
(* The main theorems: BlowupZoo Stretching.blowup (level 3 of the ladder,    *)
(* Stretching/Blowup.lean) and GeneralizedCLM.blowup (level 3.5,             *)
(* GeneralizedCLM/Blowup.lean). This file is not listed in pde_build.ml; it  *)
(* loads the development (pde_build.ml) itself when it is not loaded yet.    *)
(* ========================================================================= *)

let pde_port_dir =
  try Sys.getenv "PDE_HOL_LIGHT_PORT" with Not_found -> Sys.getcwd();;

if not (can get_const_type "gclm_fields") then
  loadt (Filename.concat pde_port_dir "pde_build.ml");;

(* ------------------------------------------------------------------------- *)
(* Level 3: Stretching.blowup.                                               *)
(* ------------------------------------------------------------------------- *)

let STRETCHING_BLOWUP = prove
 (`!A c.
     &0 < A /\ &0 < c
     ==> let Tb = (&2 * c) / A in
         let w = ode_solution (&2) (A / (&2 * c)) in
         is_classical_solution_on (&0) (stretching_fields A c)
           {t | &0 <= t /\ t < Tb} /\
         (!x. degregorio_vorticity (stretching_fields A c) x (&0) =
              --(A * x) / (x pow 2 + c pow 2)) /\
         (!t. degregorio_velocity (stretching_fields A c) (&0) t = &0) /\
         (!x t. abs(degregorio_velocity (stretching_fields A c) x t) <=
                A * (pi / &2)) /\
         (!t. t IN {t | &0 <= t /\ t < Tb}
              ==> is_greatest
                    (IMAGE (\x. abs(degregorio_vorticity
                                      (stretching_fields A c) x t))
                           (:real))
                    (w t) /\
                  lean_deriv
                    (\x. degregorio_velocity (stretching_fields A c) x t)
                    (&0) = &2 * w t) /\
         Tb = ode_blowup_time (&2) (A / (&2 * c)) /\
         tendsto_at_top w (atreal Tb within {t | t < Tb})`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP STRETCHING_BLOWUP_REST) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  MATCH_MP_TAC(TAUT `p ==> q ==> p /\ q`) THEN
  MATCH_MP_TAC STRETCHING_IS_CLASSICAL_SOLUTION_ON THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Level 3.5: GeneralizedCLM.blowup.                                         *)
(* ------------------------------------------------------------------------- *)

let GCLM_BLOWUP = prove
 (`!K b0 x0.
     &0 < K /\ &0 < b0
     ==> let Tb = (&8 * b0 pow 3) / (&3 * K) in
         let w = ode_solution (&2) ((&3 * K) / (&8 * b0 pow 3)) in
         let Ft = degregorio_translate (gclm_fields K b0) x0 in
         is_classical_solution_on (&1 / &2) Ft {t | t < Tb} /\
         (!x. degregorio_vorticity Ft x (&0) =
              --(&2 * K * (x - x0)) / ((x - x0) pow 2 + b0 pow 2) pow 2) /\
         (!t. degregorio_velocity Ft x0 t = &0) /\
         (!t. t < Tb
              ==> (!x. has_hilbert_pv (\y. degregorio_vorticity Ft y t) x
                         (lean_deriv (\y. degregorio_velocity Ft y t) x)) /\
                  is_greatest
                    (IMAGE (\x. abs(degregorio_vorticity Ft x t)) (:real))
                    (sqrt(&3) * w t) /\
                  lean_deriv (\x. degregorio_velocity Ft x t) x0 =
                  &8 / &3 * w t /\
                  (\x. degregorio_velocity Ft x t pow 2)
                  absolutely_real_integrable_on (:real) /\
                  lean_integral (:real)
                    (\x. degregorio_velocity Ft x t pow 2) =
                  (&4 * pi * K) / &3 * w t /\
                  (!x. degregorio_vorticity Ft x t =
                       inv(Tb - t) *
                       gclm_profile K
                         ((x - x0) / lean_rpow (Tb - t) (&1 / &3)))) /\
         Tb = ode_blowup_time (&2) ((&3 * K) / (&8 * b0 pow 3)) /\
         tendsto_at_top w (atreal Tb within {t | t < Tb})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[GCLM_IS_CLASSICAL_SOLUTION_ON_TRANSLATE];
    ASM_SIMP_TAC[GCLM_TRANSLATE_VORTICITY_ZERO];
    REWRITE_TAC[GCLM_TRANSLATE_VELOCITY_CENTRE];
    X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`K:real`; `b0:real`; `x0:real`; `t:real`]
                 GCLM_TRANSLATE_INTEGRAL_SQ_VELOCITY) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GCLM_HAS_HILBERT_PV_TRANSLATE; GCLM_TRANSLATE_IS_GREATEST;
                 GCLM_TRANSLATE_DERIV_VELOCITY_CENTRE;
                 GCLM_TRANSLATE_VORTICITY_EQ_PROFILE];
    REWRITE_TAC[GCLM_BLOWUP_TIME];
    REWRITE_TAC[GCLM_TENDSTO_SOLUTION]]);;

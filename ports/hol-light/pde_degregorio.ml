(* ========================================================================= *)
(* The generalized De Gregorio equation w_t + a u w_x = u_x w, u_x = H w on  *)
(* the real line (PDEAtlas PDE/Fluid/DeGregorio/Model.lean), and its         *)
(* invariance under translations in space                                    *)
(* (PDE/Fluid/DeGregorio/Translation.lean).                                  *)
(*                                                                           *)
(* Lean's DifferentiableAt of the uncurried vorticity on R x R at (x, t) is  *)
(* differentiability of p |-> lift(vorticity (p$1) (p$2)) on real^2 at       *)
(* vector[x; t]; the linear isomorphism R x R = real^2 is a homeomorphism,   *)
(* so both say the same.                                                     *)
(* ========================================================================= *)

needs "Multivariate/realanalysis.ml";;

(* DeGregorio.Fields: real vorticity and velocity, space before time. *)
let degregorio_fields_INDUCT,degregorio_fields_RECURSION = define_type
 "degregorio_fields =
    DeGregorioFields (real->real->real) (real->real->real)";;

(* DeGregorio.Fields.vorticity. *)
let degregorio_vorticity = new_recursive_definition degregorio_fields_RECURSION
 `degregorio_vorticity (DeGregorioFields w u) = w`;;

(* DeGregorio.Fields.velocity. *)
let degregorio_velocity = new_recursive_definition degregorio_fields_RECURSION
 `degregorio_velocity (DeGregorioFields w u) = u`;;

(* DeGregorio.HasClassicalRegularityOn: at every admitted time, joint        *)
(* differentiability of the vorticity at (x, t) and spatial                  *)
(* differentiability of the velocity at x.                                   *)
let has_classical_regularity_on = new_definition
 `has_classical_regularity_on (fields:degregorio_fields) (times:real->bool) <=>
    (!x t. t IN times
           ==> (\p:real^2. lift(degregorio_vorticity fields (p$1) (p$2)))
               differentiable at (vector[x; t])) /\
    (!x t. t IN times
           ==> (\y. degregorio_velocity fields y t)
               real_differentiable atreal x)`;;

(* DeGregorio.SatisfiesTransportEquationOn. *)
let satisfies_transport_equation_on = new_definition
 `satisfies_transport_equation_on (a:real) (fields:degregorio_fields)
                                  (times:real->bool) <=>
    !x t. t IN times
          ==> lean_deriv (degregorio_vorticity fields x) t +
              a * degregorio_velocity fields x t *
              lean_deriv (\y. degregorio_vorticity fields y t) x =
              lean_deriv (\y. degregorio_velocity fields y t) x *
              degregorio_vorticity fields x t`;;

(* DeGregorio.SatisfiesBiotSavartOn. *)
let satisfies_biot_savart_on = new_definition
 `satisfies_biot_savart_on (fields:degregorio_fields) (times:real->bool) <=>
    !t. t IN times
        ==> is_hilbert_pair (\x. degregorio_vorticity fields x t)
                            (lean_deriv (\x. degregorio_velocity fields x t))`;;

(* DeGregorio.IsClassicalSolutionOn. *)
let is_classical_solution_on = new_definition
 `is_classical_solution_on (a:real) (fields:degregorio_fields)
                           (times:real->bool) <=>
    has_classical_regularity_on fields times /\
    satisfies_transport_equation_on a fields times /\
    satisfies_biot_savart_on fields times`;;

(* DeGregorio.Fields.translate: the fields w(x - x0, t), u(x - x0, t). *)
let degregorio_translate = new_definition
 `degregorio_translate (fields:degregorio_fields) (x0:real) =
    DeGregorioFields (\x t. degregorio_vorticity fields (x - x0) t)
                     (\x t. degregorio_velocity fields (x - x0) t)`;;

let DEGREGORIO_TRANSLATE = prove
 (`!fields x0.
     degregorio_vorticity (degregorio_translate fields x0) =
       (\x t. degregorio_vorticity fields (x - x0) t) /\
     degregorio_velocity (degregorio_translate fields x0) =
       (\x t. degregorio_velocity fields (x - x0) t)`,
  REWRITE_TAC[degregorio_translate; degregorio_vorticity;
              degregorio_velocity]);;

(* ------------------------------------------------------------------------- *)
(* The regularity and transport parts of IsClassicalSolutionOn.translate.    *)
(* ------------------------------------------------------------------------- *)

let HAS_CLASSICAL_REGULARITY_ON_TRANSLATE = prove
 (`!fields times x0.
     has_classical_regularity_on fields times
     ==> has_classical_regularity_on (degregorio_translate fields x0) times`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[has_classical_regularity_on; DEGREGORIO_TRANSLATE] THEN
  STRIP_TAC THEN CONJ_TAC THEN MAP_EVERY X_GEN_TAC [`x:real`; `t:real`] THEN
  DISCH_TAC THENL
   [SUBGOAL_THEN
     `(\p:real^2. lift(degregorio_vorticity fields (p$1 - x0) (p$2))) =
      (\p. lift(degregorio_vorticity fields (p$1) (p$2))) o
      (\p. p - vector[x0; &0])`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; VECTOR_SUB_COMPONENT; VECTOR_2;
                  REAL_SUB_RZERO];
      ALL_TAC] THEN
    MATCH_MP_TAC DIFFERENTIABLE_CHAIN_AT THEN CONJ_TAC THENL
     [MATCH_MP_TAC DIFFERENTIABLE_SUB THEN
      REWRITE_TAC[DIFFERENTIABLE_ID; DIFFERENTIABLE_CONST];
      REWRITE_TAC[] THEN
      SUBGOAL_THEN `vector[x; t] - vector[x0; &0]:real^2 = vector[x - x0; t]`
      SUBST1_TAC THENL
       [SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_SUB_COMPONENT;
                 VECTOR_2] THEN
        REAL_ARITH_TAC;
        ASM_SIMP_TAC[]]];
    MP_TAC(BETA_RULE(ISPECL [`\y. degregorio_velocity fields y t`;
                             `x0:real`; `x:real`] REAL_DIFFERENTIABLE_SHIFT)) THEN
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[]]);;

let SATISFIES_TRANSPORT_EQUATION_ON_TRANSLATE = prove
 (`!a fields times x0.
     satisfies_transport_equation_on a fields times
     ==> satisfies_transport_equation_on a (degregorio_translate fields x0)
                                         times`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[satisfies_transport_equation_on; DEGREGORIO_TRANSLATE] THEN
  DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`x:real`; `t:real`] THEN DISCH_TAC THEN
  REWRITE_TAC[BETA_RULE(ISPECL [`\y. degregorio_vorticity fields y t`;
                                `x0:real`; `x:real`] LEAN_DERIV_SHIFT);
              BETA_RULE(ISPECL [`\y. degregorio_velocity fields y t`;
                                `x0:real`; `x:real`] LEAN_DERIV_SHIFT)] THEN
  REWRITE_TAC[ETA_AX] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x - x0:real`; `t:real`]) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* DeGregorio.Fields.hasHilbertPV_translate.                                 *)
(* ------------------------------------------------------------------------- *)

let DEGREGORIO_HAS_HILBERT_PV_TRANSLATE = prove
 (`!fields x0 x t.
     has_hilbert_pv (\y. degregorio_vorticity fields y t) (x - x0)
       (lean_deriv (\y. degregorio_velocity fields y t) (x - x0))
     ==> has_hilbert_pv
           (\y. degregorio_vorticity (degregorio_translate fields x0) y t) x
           (lean_deriv
              (\y. degregorio_velocity (degregorio_translate fields x0) y t)
              x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[DEGREGORIO_TRANSLATE] THEN
  REWRITE_TAC[BETA_RULE(ISPECL [`\y. degregorio_velocity fields y t`;
                                `x0:real`; `x:real`] LEAN_DERIV_SHIFT)] THEN
  DISCH_THEN(MP_TAC o MATCH_MP HAS_HILBERT_PV_TRANSLATE_SUB) THEN
  REWRITE_TAC[]);;

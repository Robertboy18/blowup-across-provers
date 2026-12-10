(* ========================================================================= *)
(* The explicit blowup of the vortex stretching model w_t = (H w) w of       *)
(* Constantin, Lax and Majda (BlowupZoo Stretching/Blowup.lean): the fields, *)
(* their regularity, the transport equation, the maximum of |w| and the      *)
(* level-0 solution. The Biot-Savart law is in pde_solutions.ml and the      *)
(* theorem Stretching.blowup itself in pde_blowup.ml.                        *)
(* ========================================================================= *)

needs "Multivariate/realanalysis.ml";;

(* Stretching.height A c t = c - A t / 2. *)
let stretching_height = new_definition
 `stretching_height (A:real) (c:real) (t:real) = c - (A * t) / &2`;;

(* Stretching.vorticity A c x t = -(A x) / (x^2 + b^2), b the height. *)
let stretching_vorticity = new_definition
 `stretching_vorticity (A:real) (c:real) (x:real) (t:real) =
    --(A * x) / (x pow 2 + stretching_height A c t pow 2)`;;

(* Stretching.velocity A c x t = A arctan(x / b), b the height. *)
let stretching_velocity = new_definition
 `stretching_velocity (A:real) (c:real) (x:real) (t:real) =
    A * atn(x / stretching_height A c t)`;;

(* Stretching.fields A c. *)
let stretching_fields = new_definition
 `stretching_fields (A:real) (c:real) =
    DeGregorioFields (stretching_vorticity A c) (stretching_velocity A c)`;;

(* Stretching.height_pos. *)
let STRETCHING_HEIGHT_POS = prove
 (`!A c t. &0 < A /\ t < (&2 * c) / A ==> &0 < stretching_height A c t`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[stretching_height] THEN
  UNDISCH_TAC `t < (&2 * c) / A` THEN ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN
  REAL_ARITH_TAC);;

(* Stretching.hasDerivAt_velocity. *)
let STRETCHING_HAS_DERIVATIVE_VELOCITY = prove
 (`!A c x t.
     &0 < stretching_height A c t
     ==> ((\y. stretching_velocity A c y t) has_real_derivative
          (A * stretching_height A c t) /
          (x pow 2 + stretching_height A c t pow 2)) (atreal x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[stretching_velocity] THEN
  SPEC_TAC(`stretching_height A c t`,`b:real`) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(b = &0) /\ ~(x pow 2 + b pow 2 = &0)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_NZ; SUM_SQUARES_NZ]; ALL_TAC] THEN
  REAL_DIFF_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY UNDISCH_TAC [`~(b = &0)`; `~(x pow 2 + b pow 2 = &0)`] THEN
  CONV_TAC REAL_FIELD);;

(* Stretching.hasDerivAt_vorticity. *)
let STRETCHING_HAS_DERIVATIVE_VORTICITY = prove
 (`!A c x t.
     &0 < stretching_height A c t
     ==> (stretching_vorticity A c x has_real_derivative
          --(A pow 2 * x * stretching_height A c t) /
          (x pow 2 + stretching_height A c t pow 2) pow 2) (atreal t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[stretching_height] THEN DISCH_TAC THEN
  SUBGOAL_THEN `stretching_vorticity A c x =
                (\t. --(A * x) / (x pow 2 + (c - (A * t) / &2) pow 2))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; stretching_vorticity; stretching_height];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(x pow 2 + (c - (A * t) / &2) pow 2 = &0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUM_SQUARES_NZ]; ALL_TAC] THEN
  REAL_DIFF_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~(x pow 2 + (c - (A * t) / &2) pow 2 = &0)` THEN
  CONV_TAC REAL_FIELD);;

let STRETCHING_DERIV_VELOCITY = prove
 (`!A c x t.
     &0 < stretching_height A c t
     ==> lean_deriv (\y. stretching_velocity A c y t) x =
         (A * stretching_height A c t) /
         (x pow 2 + stretching_height A c t pow 2)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LEAN_DERIV THEN
  ASM_SIMP_TAC[STRETCHING_HAS_DERIVATIVE_VELOCITY]);;

let STRETCHING_DERIV_VORTICITY = prove
 (`!A c x t.
     &0 < stretching_height A c t
     ==> lean_deriv (stretching_vorticity A c x) t =
         --(A pow 2 * x * stretching_height A c t) /
         (x pow 2 + stretching_height A c t pow 2) pow 2`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LEAN_DERIV THEN
  ASM_SIMP_TAC[STRETCHING_HAS_DERIVATIVE_VORTICITY]);;

(* ------------------------------------------------------------------------- *)
(* The regularity and transport parts of Stretching.isClassicalSolutionOn.   *)
(* ------------------------------------------------------------------------- *)

let STRETCHING_HAS_CLASSICAL_REGULARITY_ON = prove
 (`!A c. &0 < A
         ==> has_classical_regularity_on (stretching_fields A c)
               {t | &0 <= t /\ t < (&2 * c) / A}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[has_classical_regularity_on; stretching_fields;
              degregorio_vorticity; degregorio_velocity; IN_ELIM_THM] THEN
  CONJ_TAC THEN MAP_EVERY X_GEN_TAC [`x:real`; `t:real`] THEN STRIP_TAC THEN
  (SUBGOAL_THEN `&0 < stretching_height A c t` ASSUME_TAC THENL
    [MATCH_MP_TAC STRETCHING_HEIGHT_POS THEN ASM_REWRITE_TAC[]; ALL_TAC]) THENL
   [REWRITE_TAC[stretching_vorticity; stretching_height] THEN
    LD_TAC THEN REWRITE_TAC[VECTOR_2] THEN TRY REAL_ARITH_TAC THEN
    MATCH_MP_TAC SUM_SQUARES_NZ THEN
    ASM_REWRITE_TAC[GSYM stretching_height];
    REWRITE_TAC[real_differentiable] THEN
    EXISTS_TAC `(A * stretching_height A c t) /
                (x pow 2 + stretching_height A c t pow 2)` THEN
    ASM_SIMP_TAC[STRETCHING_HAS_DERIVATIVE_VELOCITY]]);;

let STRETCHING_SATISFIES_TRANSPORT_EQUATION_ON = prove
 (`!A c. &0 < A
         ==> satisfies_transport_equation_on (&0) (stretching_fields A c)
               {t | &0 <= t /\ t < (&2 * c) / A}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[satisfies_transport_equation_on; stretching_fields;
              degregorio_vorticity; degregorio_velocity; IN_ELIM_THM;
              REAL_MUL_LZERO; REAL_ADD_RID] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `t:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < stretching_height A c t` ASSUME_TAC THENL
   [MATCH_MP_TAC STRETCHING_HEIGHT_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[STRETCHING_DERIV_VORTICITY; STRETCHING_DERIV_VELOCITY] THEN
  REWRITE_TAC[stretching_vorticity] THEN
  UNDISCH_TAC `&0 < stretching_height A c t` THEN
  SPEC_TAC(`stretching_height A c t`,`b:real`) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(x pow 2 + b pow 2 = &0)` MP_TAC THENL
   [ASM_SIMP_TAC[SUM_SQUARES_NZ]; CONV_TAC REAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* Stretching.solution_two_eq and Stretching.isGreatest_abs_vorticity.       *)
(* ------------------------------------------------------------------------- *)

let STRETCHING_SOLUTION_TWO_EQ = prove
 (`!A c t. &0 < A /\ &0 < c
           ==> ode_solution (&2) (A / (&2 * c)) t =
               A / (&2 * stretching_height A c t)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ODE_SOLUTION_TWO; REAL_INV_DIV; stretching_height] THEN
  SUBGOAL_THEN `(&2 * c) / A - t = (&2 * c - A * t) / A` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < A` THEN DISCH_THEN(MP_TAC o MATCH_MP REAL_LT_IMP_NZ) THEN
    CONV_TAC REAL_FIELD;
    REWRITE_TAC[REAL_INV_DIV] THEN AP_TERM_TAC THEN REAL_ARITH_TAC]);;

let STRETCHING_MAX_LEMMA = prove
 (`!A b y. &0 < A /\ &0 < b
           ==> (A * y) / (y pow 2 + b pow 2) <= A / (&2 * b)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < y pow 2 + b pow 2` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUM_SQUARES_POS]; ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM REAL_SUB_LE] THEN
  SUBGOAL_THEN `A / (&2 * b) - (A * y) / (y pow 2 + b pow 2) =
                (A * (y - b) pow 2) / (&2 * b * (y pow 2 + b pow 2))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `~(b = &0) /\ ~(y pow 2 + b pow 2 = &0)` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_IMP_NZ]; CONV_TAC REAL_FIELD];
    MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_POW_2];
      MATCH_MP_TAC REAL_LT_IMP_LE THEN
      MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
       [REAL_ARITH_TAC; MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[]]]]);;

let STRETCHING_IS_GREATEST_ABS_VORTICITY = prove
 (`!A c t. &0 < stretching_height A c t /\ &0 < A
           ==> is_greatest
                 (IMAGE (\x. abs(stretching_vorticity A c x t)) (:real))
                 (A / (&2 * stretching_height A c t))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[stretching_vorticity] THEN
  SPEC_TAC(`stretching_height A c t`,`b:real`) THEN
  GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[is_greatest; FORALL_IN_IMAGE; IN_IMAGE; IN_UNIV] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `b:real` THEN
    SUBGOAL_THEN `abs(--(A * b) / (b pow 2 + b pow 2)) =
                  (A * b) / (b pow 2 + b pow 2)`
    SUBST1_TAC THENL
     [REWRITE_TAC[REAL_ABS_DIV; REAL_ABS_NEG; REAL_ABS_MUL] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`; SUM_SQUARES_POS];
      UNDISCH_TAC `&0 < b` THEN DISCH_THEN(MP_TAC o MATCH_MP REAL_LT_IMP_NZ) THEN
      CONV_TAC REAL_FIELD];
    X_GEN_TAC `y:real` THEN
    REWRITE_TAC[REAL_ABS_DIV; REAL_ABS_NEG; REAL_ABS_MUL] THEN
    SUBGOAL_THEN `abs(y pow 2 + b pow 2) = abs y pow 2 + b pow 2`
    SUBST1_TAC THENL
     [REWRITE_TAC[REAL_POW2_ABS] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`; SUM_SQUARES_POS];
      ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`; STRETCHING_MAX_LEMMA]]]);;

(* ------------------------------------------------------------------------- *)
(* All of Stretching.blowup except the classical-solution clause.            *)
(* ------------------------------------------------------------------------- *)

let STRETCHING_BLOWUP_REST = prove
 (`!A c. &0 < A /\ &0 < c
         ==> let Tb = (&2 * c) / A in
             let w = ode_solution (&2) (A / (&2 * c)) in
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
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[stretching_fields; degregorio_vorticity; degregorio_velocity] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[stretching_vorticity; stretching_height] THEN
    REWRITE_TAC[REAL_MUL_RZERO; real_div; REAL_MUL_LZERO; REAL_SUB_RZERO];
    REWRITE_TAC[stretching_velocity; real_div; REAL_MUL_LZERO; ATN_0;
                REAL_MUL_RZERO];
    REPEAT GEN_TAC THEN REWRITE_TAC[stretching_velocity; REAL_ABS_MUL] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; ATN_BOUND];
    X_GEN_TAC `t:real` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < stretching_height A c t` ASSUME_TAC THENL
     [MATCH_MP_TAC STRETCHING_HEIGHT_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[STRETCHING_SOLUTION_TWO_EQ; STRETCHING_IS_GREATEST_ABS_VORTICITY;
                 STRETCHING_DERIV_VELOCITY] THEN
    UNDISCH_TAC `&0 < stretching_height A c t` THEN
    DISCH_THEN(MP_TAC o MATCH_MP REAL_LT_IMP_NZ) THEN
    CONV_TAC REAL_FIELD;
    REWRITE_TAC[ODE_BLOWUP_TIME_TWO; REAL_INV_DIV];
    SUBGOAL_THEN `(&2 * c) / A = ode_blowup_time (&2) (A / (&2 * c))`
    SUBST1_TAC THENL
     [REWRITE_TAC[ODE_BLOWUP_TIME_TWO; REAL_INV_DIV];
      MATCH_MP_TAC TENDSTO_ODE_SOLUTION THEN REAL_ARITH_TAC]]);;

(* ========================================================================= *)
(* The explicit blowup of the generalized Constantin-Lax-Majda model         *)
(* w_t + u w_x / 2 = u_x w, u_x = H w (BlowupZoo GeneralizedCLM/Blowup.lean): *)
(* the fields, the height and its derivative, regularity, the transport     *)
(* equation, the maximum of |w|, the level-0 solution and the self-similar   *)
(* profile. The Biot-Savart law, the principal values, the kinetic energy    *)
(* and the theorem GeneralizedCLM.blowup itself are in other files.          *)
(* ========================================================================= *)

needs "Multivariate/realanalysis.ml";;

(* ------------------------------------------------------------------------- *)
(* Real powers with exponent 1 / 3 and positive base.                        *)
(* ------------------------------------------------------------------------- *)

let LEAN_RPOW_HAS_REAL_DERIVATIVE = prove
 (`!x y. &0 < x
         ==> ((\u. lean_rpow u y) has_real_derivative y * lean_rpow x y / x)
             (atreal x)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
  EXISTS_TAC `\u. exp(log u * y)` THEN EXISTS_TAC `x:real` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `u:real` THEN DISCH_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC LEAN_RPOW_POS THEN ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[LEAN_RPOW_POS] THEN
    REAL_DIFF_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(x = &0)` MP_TAC THENL
     [ASM_REAL_ARITH_TAC; CONV_TAC REAL_FIELD]]);;

let LEAN_RPOW_POW3 = prove
 (`!c. &0 < c ==> lean_rpow c (&1 / &3) pow 3 = c`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LEAN_RPOW_POS] THEN
  REWRITE_TAC[GSYM REAL_EXP_N; REAL_ARITH `&3 * l * &1 / &3 = l`] THEN
  ASM_SIMP_TAC[EXP_LOG]);;

let LEAN_RPOW_CUBE_ROOT = prove
 (`!s. &0 < s ==> lean_rpow (s pow 3) (&1 / &3) = s`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LEAN_RPOW_POS; REAL_POW_LT; LOG_POW] THEN
  REWRITE_TAC[REAL_ARITH `(&3 * l) * &1 / &3 = l`] THEN ASM_SIMP_TAC[EXP_LOG]);;

let LEAN_RPOW_MUL = prove
 (`!x y z. &0 < x /\ &0 < y
           ==> lean_rpow (x * y) z = lean_rpow x z * lean_rpow y z`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[LEAN_RPOW_POS; REAL_LT_MUL; LOG_MUL; REAL_ADD_RDISTRIB;
               REAL_EXP_ADD]);;

(* Set.range is invariant under translation of the variable. *)
let IMAGE_SHIFT_UNIV = prove
 (`!f:real->A a. IMAGE (\x. f(x - a)) (:real) = IMAGE f (:real)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN
  X_GEN_TAC `y:A` THEN EQ_TAC THEN DISCH_THEN(X_CHOOSE_TAC `z:real`) THENL
   [EXISTS_TAC `z - a:real` THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `z + a:real` THEN
    ASM_REWRITE_TAC[REAL_ARITH `(z + a) - a = z`]]);;

(* ------------------------------------------------------------------------- *)
(* The fields.                                                               *)
(* ------------------------------------------------------------------------- *)

(* GeneralizedCLM.height K b0 t = (b0^3 - 3 K t / 8) ^ (1 / 3). *)
let gclm_height = new_definition
 `gclm_height (K:real) (b0:real) (t:real) =
    lean_rpow (b0 pow 3 - (&3 * K * t) / &8) (&1 / &3)`;;

(* GeneralizedCLM.vorticity K b0 x t = -(2 K x) / (x^2 + b^2)^2. *)
let gclm_vorticity = new_definition
 `gclm_vorticity (K:real) (b0:real) (x:real) (t:real) =
    --(&2 * K * x) / (x pow 2 + gclm_height K b0 t pow 2) pow 2`;;

(* GeneralizedCLM.velocity K b0 x t = K x / (b (x^2 + b^2)). *)
let gclm_velocity = new_definition
 `gclm_velocity (K:real) (b0:real) (x:real) (t:real) =
    (K * x) / (gclm_height K b0 t * (x pow 2 + gclm_height K b0 t pow 2))`;;

(* GeneralizedCLM.fields K b0. *)
let gclm_fields = new_definition
 `gclm_fields (K:real) (b0:real) =
    DeGregorioFields (gclm_vorticity K b0) (gclm_velocity K b0)`;;

(* GeneralizedCLM.profile K xi = -(2 K xi) / (xi^2 + beta^2)^2 with          *)
(* beta = (3 K / 8) ^ (1 / 3).                                               *)
let gclm_profile = new_definition
 `gclm_profile (K:real) (xi:real) =
    --(&2 * K * xi) /
    (xi pow 2 + lean_rpow ((&3 * K) / &8) (&1 / &3) pow 2) pow 2`;;

(* ------------------------------------------------------------------------- *)
(* cube_pos, height_pos, height_pow_three, hasDerivAt_height.                *)
(* ------------------------------------------------------------------------- *)

let GCLM_CUBE_POS = prove
 (`!K b0 t. &0 < K /\ t < (&8 * b0 pow 3) / (&3 * K)
            ==> &0 < b0 pow 3 - (&3 * K * t) / &8`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &3 * K` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `t < (&8 * b0 pow 3) / (&3 * K)` THEN
  ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN REAL_ARITH_TAC);;

let GCLM_HEIGHT_POS = prove
 (`!K b0 t. &0 < b0 pow 3 - (&3 * K * t) / &8 ==> &0 < gclm_height K b0 t`,
  SIMP_TAC[gclm_height; LEAN_RPOW_POS_LT]);;

let GCLM_HEIGHT_POW_THREE = prove
 (`!K b0 t. &0 < b0 pow 3 - (&3 * K * t) / &8
            ==> gclm_height K b0 t pow 3 = b0 pow 3 - (&3 * K * t) / &8`,
  SIMP_TAC[gclm_height; LEAN_RPOW_POW3]);;

let GCLM_HEIGHT_ZERO = prove
 (`!K b0. &0 < b0 ==> gclm_height K b0 (&0) = b0`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[gclm_height; REAL_MUL_RZERO; REAL_ARITH `&0 / &8 = &0`;
              REAL_SUB_RZERO] THEN
  ASM_SIMP_TAC[LEAN_RPOW_CUBE_ROOT]);;

let GCLM_HAS_DERIVATIVE_HEIGHT = prove
 (`!K b0 t. &0 < b0 pow 3 - (&3 * K * t) / &8
            ==> (gclm_height K b0 has_real_derivative
                 --K / (&8 * gclm_height K b0 t pow 2)) (atreal t)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\t. b0 pow 3 - (&3 * K * t) / &8`;
                 `\c. lean_rpow c (&1 / &3)`;
                 `--(&3 * K) / &8`;
                 `&1 / &3 * lean_rpow (b0 pow 3 - (&3 * K * t) / &8) (&1 / &3) /
                  (b0 pow 3 - (&3 * K * t) / &8)`;
                 `t:real`] REAL_DIFF_CHAIN_ATREAL) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[] THEN CONJ_TAC THENL
     [REAL_DIFF_TAC THEN REAL_ARITH_TAC;
      MATCH_MP_TAC LEAN_RPOW_HAS_REAL_DERIVATIVE THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\c. lean_rpow c (&1 / &3)) o
                (\t. b0 pow 3 - (&3 * K * t) / &8) =
                gclm_height K b0`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; gclm_height]; ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM gclm_height] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP GCLM_HEIGHT_POW_THREE th)]) THEN
  SUBGOAL_THEN `~(gclm_height K b0 t = &0)` MP_TAC THENL
   [ASM_SIMP_TAC[GCLM_HEIGHT_POS; REAL_LT_IMP_NZ]; ALL_TAC] THEN
  SPEC_TAC(`gclm_height K b0 t`,`b:real`) THEN CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* hasDerivAt_vorticity (in time and in space), hasDerivAt_velocity.         *)
(* ------------------------------------------------------------------------- *)

let GCLM_HAS_DERIVATIVE_VORTICITY = prove
 (`!K b0 x t.
     &0 < b0 pow 3 - (&3 * K * t) / &8
     ==> (gclm_vorticity K b0 x has_real_derivative
          --(K pow 2 * x) /
          (gclm_height K b0 t * (x pow 2 + gclm_height K b0 t pow 2) pow 3))
         (atreal t)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < gclm_height K b0 t` ASSUME_TAC THENL
   [MATCH_MP_TAC GCLM_HEIGHT_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `gclm_vorticity K b0 x =
                (\c. --(&2 * K * x) / (x pow 2 + c pow 2) pow 2) o
                gclm_height K b0`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; gclm_vorticity]; ALL_TAC] THEN
  MP_TAC(ISPECL [`gclm_height K b0`;
                 `\c. --(&2 * K * x) / (x pow 2 + c pow 2) pow 2`;
                 `--K / (&8 * gclm_height K b0 t pow 2)`;
                 `(&8 * K * x * gclm_height K b0 t) /
                  (x pow 2 + gclm_height K b0 t pow 2) pow 3`;
                 `t:real`] REAL_DIFF_CHAIN_ATREAL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GCLM_HAS_DERIVATIVE_HEIGHT] THEN
    UNDISCH_TAC `&0 < gclm_height K b0 t` THEN
    SPEC_TAC(`gclm_height K b0 t`,`b:real`) THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(x pow 2 + b pow 2 = &0)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[SUM_SQUARES_NZ]; ALL_TAC] THEN
    REAL_DIFF_TAC THEN ASM_REWRITE_TAC[REAL_POW_EQ_0; ARITH_EQ] THEN
    UNDISCH_TAC `~(x pow 2 + b pow 2 = &0)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  UNDISCH_TAC `&0 < gclm_height K b0 t` THEN
  SPEC_TAC(`gclm_height K b0 t`,`b:real`) THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(b = &0) /\ ~(x pow 2 + b pow 2 = &0)` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_NZ; SUM_SQUARES_NZ]; CONV_TAC REAL_FIELD]);;

let GCLM_HAS_DERIVATIVE_VORTICITY_X = prove
 (`!K b0 x t.
     &0 < gclm_height K b0 t
     ==> ((\y. gclm_vorticity K b0 y t) has_real_derivative
          (--(&2 * K) * (gclm_height K b0 t pow 2 - &3 * x pow 2)) /
          (x pow 2 + gclm_height K b0 t pow 2) pow 3) (atreal x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[gclm_vorticity] THEN
  SPEC_TAC(`gclm_height K b0 t`,`b:real`) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(x pow 2 + b pow 2 = &0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SUM_SQUARES_NZ]; ALL_TAC] THEN
  REAL_DIFF_TAC THEN ASM_REWRITE_TAC[REAL_POW_EQ_0; ARITH_EQ] THEN
  UNDISCH_TAC `~(x pow 2 + b pow 2 = &0)` THEN CONV_TAC REAL_FIELD);;

let GCLM_HAS_DERIVATIVE_VELOCITY = prove
 (`!K b0 x t.
     &0 < gclm_height K b0 t
     ==> ((\y. gclm_velocity K b0 y t) has_real_derivative
          K / gclm_height K b0 t *
          ((gclm_height K b0 t pow 2 - x pow 2) /
           (gclm_height K b0 t pow 2 + x pow 2) pow 2)) (atreal x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[gclm_velocity] THEN
  SPEC_TAC(`gclm_height K b0 t`,`b:real`) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(b = &0) /\ ~(x pow 2 + b pow 2 = &0)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_NZ; SUM_SQUARES_NZ]; ALL_TAC] THEN
  REAL_DIFF_TAC THEN ASM_REWRITE_TAC[REAL_ENTIRE] THEN
  MAP_EVERY UNDISCH_TAC [`~(b = &0)`; `~(x pow 2 + b pow 2 = &0)`] THEN
  CONV_TAC REAL_FIELD);;

let GCLM_DERIV_VORTICITY = prove
 (`!K b0 x t.
     &0 < b0 pow 3 - (&3 * K * t) / &8
     ==> lean_deriv (gclm_vorticity K b0 x) t =
         --(K pow 2 * x) /
         (gclm_height K b0 t * (x pow 2 + gclm_height K b0 t pow 2) pow 3)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LEAN_DERIV THEN
  ASM_SIMP_TAC[GCLM_HAS_DERIVATIVE_VORTICITY]);;

let GCLM_DERIV_VORTICITY_X = prove
 (`!K b0 x t.
     &0 < gclm_height K b0 t
     ==> lean_deriv (\y. gclm_vorticity K b0 y t) x =
         (--(&2 * K) * (gclm_height K b0 t pow 2 - &3 * x pow 2)) /
         (x pow 2 + gclm_height K b0 t pow 2) pow 3`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LEAN_DERIV THEN
  ASM_SIMP_TAC[GCLM_HAS_DERIVATIVE_VORTICITY_X]);;

let GCLM_DERIV_VELOCITY = prove
 (`!K b0 x t.
     &0 < gclm_height K b0 t
     ==> lean_deriv (\y. gclm_velocity K b0 y t) x =
         K / gclm_height K b0 t *
         ((gclm_height K b0 t pow 2 - x pow 2) /
          (gclm_height K b0 t pow 2 + x pow 2) pow 2)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LEAN_DERIV THEN
  ASM_SIMP_TAC[GCLM_HAS_DERIVATIVE_VELOCITY]);;

(* GeneralizedCLM.vorticity_eq_deriv_poisson. *)
let GCLM_VORTICITY_EQ_DERIV_POISSON = prove
 (`!K b0 t.
     &0 < gclm_height K b0 t
     ==> (\x. gclm_vorticity K b0 x t) =
         (\x. K / gclm_height K b0 t *
              (--(&2 * gclm_height K b0 t * x) /
               (gclm_height K b0 t pow 2 + x pow 2) pow 2))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; gclm_vorticity] THEN
  SPEC_TAC(`gclm_height K b0 t`,`b:real`) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(b = &0) /\ ~(x pow 2 + b pow 2 = &0)` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_NZ; SUM_SQUARES_NZ]; CONV_TAC REAL_FIELD]);;

(* The velocity gradient as a function, where the height is positive. *)
let GCLM_DERIV_VELOCITY_FUN = prove
 (`!K b0 t.
     &0 < gclm_height K b0 t
     ==> lean_deriv (\y. gclm_velocity K b0 y t) =
         (\x. K / gclm_height K b0 t *
              ((gclm_height K b0 t pow 2 - x pow 2) /
               (gclm_height K b0 t pow 2 + x pow 2) pow 2))`,
  SIMP_TAC[FUN_EQ_THM; GCLM_DERIV_VELOCITY]);;

(* ------------------------------------------------------------------------- *)
(* The regularity and transport parts of GeneralizedCLM.isClassicalSolutionOn *)
(* ------------------------------------------------------------------------- *)

let GCLM_HAS_CLASSICAL_REGULARITY_ON = prove
 (`!K b0. &0 < K
          ==> has_classical_regularity_on (gclm_fields K b0)
                {t | t < (&8 * b0 pow 3) / (&3 * K)}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[has_classical_regularity_on; gclm_fields;
              degregorio_vorticity; degregorio_velocity; IN_ELIM_THM] THEN
  CONJ_TAC THEN MAP_EVERY X_GEN_TAC [`x:real`; `t:real`] THEN DISCH_TAC THEN
  (SUBGOAL_THEN `&0 < b0 pow 3 - (&3 * K * t) / &8` ASSUME_TAC THENL
    [MATCH_MP_TAC GCLM_CUBE_POS THEN ASM_REWRITE_TAC[]; ALL_TAC]) THENL
   [REWRITE_TAC[gclm_vorticity; gclm_height] THEN
    LD_TAC THEN REWRITE_TAC[VECTOR_2] THEN
    ASM_SIMP_TAC[REAL_POW_EQ_0; ARITH_EQ; SUM_SQUARES_NZ; LEAN_RPOW_POS_LT;
                 REAL_ARITH `~(&8 = &0)`];
    REWRITE_TAC[real_differentiable] THEN
    ASM_MESON_TAC[GCLM_HAS_DERIVATIVE_VELOCITY; GCLM_HEIGHT_POS]]);;

let GCLM_SATISFIES_TRANSPORT_EQUATION_ON = prove
 (`!K b0. &0 < K
          ==> satisfies_transport_equation_on (&1 / &2) (gclm_fields K b0)
                {t | t < (&8 * b0 pow 3) / (&3 * K)}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[satisfies_transport_equation_on; gclm_fields;
              degregorio_vorticity; degregorio_velocity; IN_ELIM_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `t:real`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < b0 pow 3 - (&3 * K * t) / &8` ASSUME_TAC THENL
   [MATCH_MP_TAC GCLM_CUBE_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < gclm_height K b0 t` ASSUME_TAC THENL
   [MATCH_MP_TAC GCLM_HEIGHT_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[GCLM_DERIV_VORTICITY; GCLM_DERIV_VORTICITY_X;
               GCLM_DERIV_VELOCITY] THEN
  REWRITE_TAC[gclm_vorticity; gclm_velocity] THEN
  UNDISCH_TAC `&0 < gclm_height K b0 t` THEN
  SPEC_TAC(`gclm_height K b0 t`,`b:real`) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(b = &0) /\ ~(x pow 2 + b pow 2 = &0)` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_NZ; SUM_SQUARES_NZ]; CONV_TAC REAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* solution_two_eq, isGreatest_abs_vorticity.                                *)
(* ------------------------------------------------------------------------- *)

let GCLM_SOLUTION_TWO_EQ = prove
 (`!K b0 t.
     &0 < K /\ &0 < b0 pow 3 - (&3 * K * t) / &8
     ==> ode_solution (&2) ((&3 * K) / (&8 * b0 pow 3)) t =
         (&3 * K) / (&8 * gclm_height K b0 t pow 3)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GCLM_HEIGHT_POW_THREE] THEN
  REWRITE_TAC[ODE_SOLUTION_TWO; REAL_INV_DIV] THEN
  SUBGOAL_THEN `(&8 * b0 pow 3) / (&3 * K) - t =
                (&8 * (b0 pow 3 - (&3 * K * t) / &8)) / (&3 * K)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < K` THEN DISCH_THEN(MP_TAC o MATCH_MP REAL_LT_IMP_NZ) THEN
    CONV_TAC REAL_FIELD;
    REWRITE_TAC[REAL_INV_DIV]]);;

let GCLM_MAX_LEMMA = prove
 (`!K b y. &0 < K /\ &0 < b /\ &0 <= y
           ==> (&2 * K * y) / (y pow 2 + b pow 2) pow 2 <=
               sqrt(&3) * ((&3 * K) / (&8 * b pow 3))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < sqrt(&3) /\ sqrt(&3) pow 2 = &3` STRIP_ASSUME_TAC THENL
   [SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_ARITH `&0 < &3 /\ &0 <= &3`];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM REAL_SUB_LE] THEN
  SUBGOAL_THEN
   `sqrt(&3) * ((&3 * K) / (&8 * b pow 3)) -
    (&2 * K * y) / (y pow 2 + b pow 2) pow 2 =
    (K * (sqrt(&3) * y - b) pow 2 *
     (sqrt(&3) * y pow 2 + &2 * b * y + &3 * sqrt(&3) * b pow 2)) /
    (&8 * b pow 3 * (y pow 2 + b pow 2) pow 2)`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `~(b = &0) /\ ~(y pow 2 + b pow 2 = &0)` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_IMP_NZ; SUM_SQUARES_NZ]; ALL_TAC] THEN
    UNDISCH_TAC `sqrt(&3) pow 2 = &3` THEN
    SPEC_TAC(`sqrt(&3)`,`s:real`) THEN CONV_TAC REAL_FIELD;
    MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THEN
    REPEAT((MATCH_MP_TAC REAL_LE_MUL ORELSE MATCH_MP_TAC REAL_LE_ADD) THEN
           CONJ_TAC) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_POW_2; REAL_POW_LE; REAL_POS]]);;

let GCLM_IS_GREATEST_ABS_VORTICITY = prove
 (`!K b0 t.
     &0 < K /\ &0 < gclm_height K b0 t
     ==> is_greatest (IMAGE (\x. abs(gclm_vorticity K b0 x t)) (:real))
                     (sqrt(&3) * ((&3 * K) / (&8 * gclm_height K b0 t pow 3)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[gclm_vorticity] THEN
  SPEC_TAC(`gclm_height K b0 t`,`b:real`) THEN
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < sqrt(&3) /\ sqrt(&3) pow 2 = &3` STRIP_ASSUME_TAC THENL
   [SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_ARITH `&0 < &3 /\ &0 <= &3`];
    ALL_TAC] THEN
  REWRITE_TAC[is_greatest; FORALL_IN_IMAGE; IN_IMAGE; IN_UNIV] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `b / sqrt(&3)` THEN
    SUBGOAL_THEN `&0 < b / sqrt(&3)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_DIV]; ALL_TAC] THEN
    REWRITE_TAC[REAL_ABS_DIV; REAL_ABS_NEG; REAL_ABS_MUL; REAL_ABS_POW;
                REAL_ABS_NUM] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`; SUM_SQUARES_POS] THEN
    SUBGOAL_THEN `~(b = &0) /\ ~(sqrt(&3) = &0) /\
                  ~((b / sqrt(&3)) pow 2 + b pow 2 = &0)`
    MP_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_IMP_NZ; SUM_SQUARES_NZ]; ALL_TAC] THEN
    UNDISCH_TAC `sqrt(&3) pow 2 = &3` THEN
    SPEC_TAC(`sqrt(&3)`,`s:real`) THEN CONV_TAC REAL_FIELD;
    X_GEN_TAC `x:real` THEN
    REWRITE_TAC[REAL_ABS_DIV; REAL_ABS_NEG; REAL_ABS_MUL; REAL_ABS_POW;
                REAL_ABS_NUM] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`; SUM_SQUARES_POS] THEN
    SUBGOAL_THEN `x pow 2 = abs x pow 2` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_POW2_ABS]; ALL_TAC] THEN
    MATCH_MP_TAC GCLM_MAX_LEMMA THEN ASM_REWRITE_TAC[REAL_ABS_POS]]);;

(* ------------------------------------------------------------------------- *)
(* vorticity_eq_profile, profile_sqrt.                                       *)
(* ------------------------------------------------------------------------- *)

let GCLM_PROFILE_KEY = prove
 (`!K x beta r.
     &0 < beta /\ &0 < r
     ==> --(&2 * K * x) / (x pow 2 + (beta * r) pow 2) pow 2 =
         inv(r pow 3) *
         (--(&2 * K * (x / r)) / ((x / r) pow 2 + beta pow 2) pow 2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(r = &0) /\ ~(x pow 2 + (beta * r) pow 2 = &0) /\
                ~((x / r) pow 2 + beta pow 2 = &0)` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_NZ; SUM_SQUARES_NZ; REAL_LT_MUL];
    CONV_TAC REAL_FIELD]);;

let GCLM_VORTICITY_EQ_PROFILE = prove
 (`!K b0 x t.
     &0 < K /\ t < (&8 * b0 pow 3) / (&3 * K)
     ==> gclm_vorticity K b0 x t =
         inv((&8 * b0 pow 3) / (&3 * K) - t) *
         gclm_profile K
           (x / lean_rpow ((&8 * b0 pow 3) / (&3 * K) - t) (&1 / &3))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < (&8 * b0 pow 3) / (&3 * K) - t` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (&3 * K) / &8` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[gclm_vorticity; gclm_profile] THEN
  SUBGOAL_THEN
   `gclm_height K b0 t =
    lean_rpow ((&3 * K) / &8) (&1 / &3) *
    lean_rpow ((&8 * b0 pow 3) / (&3 * K) - t) (&1 / &3)`
  SUBST1_TAC THENL
   [MP_TAC(SPECL [`(&3 * K) / &8`; `(&8 * b0 pow 3) / (&3 * K) - t`;
                  `&1 / &3`] LEAN_RPOW_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[gclm_height] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    UNDISCH_TAC `&0 < K` THEN DISCH_THEN(MP_TAC o MATCH_MP REAL_LT_IMP_NZ) THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 < lean_rpow ((&3 * K) / &8) (&1 / &3) /\
    &0 < lean_rpow ((&8 * b0 pow 3) / (&3 * K) - t) (&1 / &3)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[LEAN_RPOW_POS_LT]; ALL_TAC] THEN
  ASM_SIMP_TAC[GCLM_PROFILE_KEY; LEAN_RPOW_POW3]);;

let GCLM_PROFILE_SQRT = prove
 (`!xi. gclm_profile (sqrt(&3 / &8)) xi =
        --(&2 * sqrt(&3 / &8) * xi) / (xi pow 2 + sqrt(&3 / &8) pow 2) pow 2`,
  GEN_TAC THEN REWRITE_TAC[gclm_profile] THEN
  SUBGOAL_THEN `(&3 * sqrt(&3 / &8)) / &8 = sqrt(&3 / &8) pow 3`
  SUBST1_TAC THENL
   [ONCE_REWRITE_TAC[REAL_ARITH `s pow 3 = s * s pow 2`] THEN
    SIMP_TAC[SQRT_POW_2; REAL_ARITH `&0 <= &3 / &8`] THEN REAL_ARITH_TAC;
    SIMP_TAC[LEAN_RPOW_CUBE_ROOT; SQRT_POS_LT; REAL_ARITH `&0 < &3 / &8`]]);;

(* ------------------------------------------------------------------------- *)
(* The translated fields at the centre, their maximum and their profile.     *)
(* ------------------------------------------------------------------------- *)

let GCLM_TRANSLATE = prove
 (`!K b0 x0.
     degregorio_vorticity (degregorio_translate (gclm_fields K b0) x0) =
       (\x t. gclm_vorticity K b0 (x - x0) t) /\
     degregorio_velocity (degregorio_translate (gclm_fields K b0) x0) =
       (\x t. gclm_velocity K b0 (x - x0) t)`,
  REWRITE_TAC[DEGREGORIO_TRANSLATE; gclm_fields; degregorio_vorticity;
              degregorio_velocity]);;

let GCLM_TRANSLATE_VORTICITY_ZERO = prove
 (`!K b0 x0 x.
     &0 < b0
     ==> degregorio_vorticity (degregorio_translate (gclm_fields K b0) x0) x
           (&0) =
         --(&2 * K * (x - x0)) / ((x - x0) pow 2 + b0 pow 2) pow 2`,
  SIMP_TAC[GCLM_TRANSLATE; gclm_vorticity; GCLM_HEIGHT_ZERO]);;

let GCLM_TRANSLATE_VELOCITY_CENTRE = prove
 (`!K b0 x0 t.
     degregorio_velocity (degregorio_translate (gclm_fields K b0) x0) x0 t =
     &0`,
  REWRITE_TAC[GCLM_TRANSLATE; gclm_velocity; REAL_SUB_REFL; REAL_MUL_RZERO;
              real_div; REAL_MUL_LZERO]);;

let GCLM_TRANSLATE_IS_GREATEST = prove
 (`!K b0 x0 t.
     &0 < K /\ t < (&8 * b0 pow 3) / (&3 * K)
     ==> is_greatest
           (IMAGE (\x. abs(degregorio_vorticity
                             (degregorio_translate (gclm_fields K b0) x0) x t))
                  (:real))
           (sqrt(&3) * ode_solution (&2) ((&3 * K) / (&8 * b0 pow 3)) t)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < b0 pow 3 - (&3 * K * t) / &8` ASSUME_TAC THENL
   [MATCH_MP_TAC GCLM_CUBE_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[GCLM_SOLUTION_TWO_EQ] THEN REWRITE_TAC[GCLM_TRANSLATE] THEN
  REWRITE_TAC[BETA_RULE(ISPECL [`\y. abs(gclm_vorticity K b0 y t)`;
                                `x0:real`] IMAGE_SHIFT_UNIV)] THEN
  MATCH_MP_TAC GCLM_IS_GREATEST_ABS_VORTICITY THEN
  ASM_SIMP_TAC[GCLM_HEIGHT_POS]);;

let GCLM_TRANSLATE_DERIV_VELOCITY_CENTRE = prove
 (`!K b0 x0 t.
     &0 < K /\ t < (&8 * b0 pow 3) / (&3 * K)
     ==> lean_deriv
           (\x. degregorio_velocity
                  (degregorio_translate (gclm_fields K b0) x0) x t) x0 =
         &8 / &3 * ode_solution (&2) ((&3 * K) / (&8 * b0 pow 3)) t`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < b0 pow 3 - (&3 * K * t) / &8` ASSUME_TAC THENL
   [MATCH_MP_TAC GCLM_CUBE_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < gclm_height K b0 t` ASSUME_TAC THENL
   [MATCH_MP_TAC GCLM_HEIGHT_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[GCLM_SOLUTION_TWO_EQ] THEN REWRITE_TAC[GCLM_TRANSLATE] THEN
  REWRITE_TAC[BETA_RULE(ISPECL [`\y. gclm_velocity K b0 y t`;
                                `x0:real`; `x0:real`] LEAN_DERIV_SHIFT)] THEN
  ASM_SIMP_TAC[GCLM_DERIV_VELOCITY; REAL_SUB_REFL] THEN
  UNDISCH_TAC `&0 < gclm_height K b0 t` THEN
  SPEC_TAC(`gclm_height K b0 t`,`b:real`) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(b = &0)` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_NZ]; CONV_TAC REAL_FIELD]);;

let GCLM_TRANSLATE_VORTICITY_EQ_PROFILE = prove
 (`!K b0 x0 x t.
     &0 < K /\ t < (&8 * b0 pow 3) / (&3 * K)
     ==> degregorio_vorticity (degregorio_translate (gclm_fields K b0) x0) x t =
         inv((&8 * b0 pow 3) / (&3 * K) - t) *
         gclm_profile K
           ((x - x0) / lean_rpow ((&8 * b0 pow 3) / (&3 * K) - t) (&1 / &3))`,
  SIMP_TAC[GCLM_TRANSLATE; GCLM_VORTICITY_EQ_PROFILE]);;

let GCLM_BLOWUP_TIME = prove
 (`!K b0. (&8 * b0 pow 3) / (&3 * K) =
          ode_blowup_time (&2) ((&3 * K) / (&8 * b0 pow 3))`,
  REWRITE_TAC[ODE_BLOWUP_TIME_TWO; REAL_INV_DIV]);;

let GCLM_TENDSTO_SOLUTION = prove
 (`!K b0. tendsto_at_top (ode_solution (&2) ((&3 * K) / (&8 * b0 pow 3)))
            (atreal ((&8 * b0 pow 3) / (&3 * K)) within
             {t | t < (&8 * b0 pow 3) / (&3 * K)})`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GCLM_BLOWUP_TIME] THEN
  MATCH_MP_TAC TENDSTO_ODE_SOLUTION THEN REAL_ARITH_TAC);;

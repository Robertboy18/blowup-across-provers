(* ========================================================================= *)
(* Integrals and principal values for the explicit GCLM blowup (PDEAtlas     *)
(* RealPair/Poisson.lean and Poisson/Derivative.lean, BlowupZoo              *)
(* GeneralizedCLM/Blowup.lean): improper integrals from antiderivatives,     *)
(* the Cauchy integral, the integral of the squared conjugate Poisson        *)
(* kernel, the kinetic energy of the GCLM velocity, and the Hilbert          *)
(* principal value of the derivative of the Poisson kernel and of the GCLM   *)
(* vorticity. Uses pde_lean.ml, pde_pv.ml, pde_degregorio.ml, pde_gclm.ml.   *)
(* ========================================================================= *)

needs "Multivariate/realanalysis.ml";;

(* ------------------------------------------------------------------------- *)
(* Improper integrals over {t | a <= abs t} by truncation to                 *)
(* a <= abs t <= a + k, from an antiderivative with limits at both ends.     *)
(* ------------------------------------------------------------------------- *)

let IMPROPER_TRUNC_INTEGRAL = prove
 (`!g G a k.
     &0 <= a /\ (!t. a <= abs t ==> (G has_real_derivative g t) (atreal t))
     ==> ((\t. if a <= abs t /\ abs t <= a + &k then g t else &0)
          has_real_integral ((G(a + &k) - G a) + (G(--a) - G(--a - &k))))
         (:real)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!t. (a <= abs t /\ abs t <= a + &k) <=>
        t IN real_interval[a,a + &k] UNION real_interval[--a - &k,--a]`
   (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[IN_UNION; IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[HAS_REAL_INTEGRAL_RESTRICT_UNIV] THEN
  MATCH_MP_TAC HAS_REAL_INTEGRAL_UNION THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS THEN
    REWRITE_TAC[IN_REAL_INTERVAL; REAL_LE_ADDR; REAL_POS] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS THEN
    REWRITE_TAC[IN_REAL_INTERVAL] THEN CONJ_TAC THENL
     [MP_TAC(SPEC `k:num` REAL_POS) THEN REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_NEGLIGIBLE_SUBSET THEN EXISTS_TAC `{&0}` THEN
    REWRITE_TAC[REAL_NEGLIGIBLE_SING; SUBSET; IN_INTER; IN_REAL_INTERVAL;
                IN_SING] THEN
    ASM_REAL_ARITH_TAC]);;

let REALLIM_POSINFINITY_OFFSET = prove
 (`!f l a. (f ---> l) at_posinfinity
           ==> ((\x. f(a + x)) ---> l) at_posinfinity`,
  REPEAT GEN_TAC THEN REWRITE_TAC[REALLIM_AT_POSINFINITY] THEN
  DISCH_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN EXISTS_TAC `b - a:real` THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REAL_ARITH_TAC);;

let REALLIM_NEGINFINITY_REFLECT_OFFSET = prove
 (`!f l a. (f ---> l) at_neginfinity
           ==> ((\x. f(a - x)) ---> l) at_posinfinity`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[REALLIM_AT_POSINFINITY; REALLIM_AT_NEGINFINITY] THEN
  DISCH_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN EXISTS_TAC `a - b:real` THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REAL_ARITH_TAC);;

let REALLIM_POSINFINITY_SHIFT = prove
 (`!f l a. (f ---> l) at_posinfinity
           ==> ((\x. f(x - a)) ---> l) at_posinfinity`,
  REPEAT GEN_TAC THEN REWRITE_TAC[REALLIM_AT_POSINFINITY] THEN
  DISCH_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN EXISTS_TAC `b + a:real` THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REAL_ARITH_TAC);;

let REALLIM_NEGINFINITY_SHIFT = prove
 (`!f l a. (f ---> l) at_neginfinity
           ==> ((\x. f(x - a)) ---> l) at_neginfinity`,
  REPEAT GEN_TAC THEN REWRITE_TAC[REALLIM_AT_NEGINFINITY] THEN
  DISCH_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:real`) THEN EXISTS_TAC `b + a:real` THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REAL_ARITH_TAC);;

let IMPROPER_TRUNC_LIMIT = prove
 (`!G a l m.
     (G ---> l) at_posinfinity /\ (G ---> m) at_neginfinity
     ==> ((\k. (G(a + &k) - G a) + (G(--a) - G(--a - &k))) --->
          ((l - G a) + (G(--a) - m))) sequentially`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REALLIM_ADD THEN CONJ_TAC THEN
  MATCH_MP_TAC REALLIM_SUB THEN REWRITE_TAC[REALLIM_CONST] THENL
   [MP_TAC(ISPECL [`\x. (G:real->real)(a + x)`; `l:real`]
      REALLIM_POSINFINITY_SEQUENTIALLY) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC REALLIM_POSINFINITY_OFFSET THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`\x. (G:real->real)(--a - x)`; `m:real`]
      REALLIM_POSINFINITY_SEQUENTIALLY) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC REALLIM_NEGINFINITY_REFLECT_OFFSET THEN ASM_REWRITE_TAC[]]);;

let IMPROPER_TRUNC_POINTWISE = prove
 (`!g a t. &0 <= a
           ==> ((\k. if a <= abs t /\ abs t <= a + &k then g t else &0) --->
                (if a <= abs t then g t else &0)) sequentially`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REALLIM_EVENTUALLY THEN
  REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN
  MP_TAC(SPEC `abs t` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N:num` THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `abs t <= a + &n` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `x <= &N /\ &N <= &n /\ &0 <= a ==> x <= a + &n`) THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LE];
    ASM_REWRITE_TAC[]]);;

let IMPROPER_INTEGRAL_LIMIT = prove
 (`!g G a l m.
     &0 <= a /\ (!t. a <= abs t ==> (G has_real_derivative g t) (atreal t)) /\
     (G ---> l) at_posinfinity /\ (G ---> m) at_neginfinity /\
     (\t. if a <= abs t then g t else &0) real_integrable_on (:real) /\
     ((\k. real_integral (:real)
             (\t. if a <= abs t /\ abs t <= a + &k then g t else &0)) --->
      real_integral (:real) (\t. if a <= abs t then g t else &0)) sequentially
     ==> ((\t. if a <= abs t then g t else &0) has_real_integral
          ((l - G a) + (G(--a) - m))) (:real)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `real_integral (:real) (\t. if a <= abs t then g t else &0) =
    (l - G a) + (G(--a) - m)`
  (fun th -> ASM_MESON_TAC[th; REAL_INTEGRABLE_INTEGRAL]) THEN
  SUBGOAL_THEN
   `(\k. real_integral (:real)
           (\t. if a <= abs t /\ abs t <= a + &k then g t else &0)) =
    (\k. (G(a + &k) - G a) + (G(--a) - G(--a - &k)))`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
    MATCH_MP_TAC IMPROPER_TRUNC_INTEGRAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(ISPEC `sequentially` REALLIM_UNIQUE) THEN
  EXISTS_TAC `\k. ((G:real->real)(a + &k) - G a) + (G(--a) - G(--a - &k))` THEN
  ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN
  MATCH_MP_TAC IMPROPER_TRUNC_LIMIT THEN ASM_REWRITE_TAC[]);;

let IMPROPER_INTEGRAL_POS = prove
 (`!g G a l m.
     &0 <= a /\ (!t. a <= abs t ==> (G has_real_derivative g t) (atreal t)) /\
     (!t. a <= abs t ==> &0 <= g t) /\
     (G ---> l) at_posinfinity /\ (G ---> m) at_neginfinity
     ==> g absolutely_real_integrable_on {t | a <= abs t} /\
         (g has_real_integral ((l - G a) + (G(--a) - m))) {t | a <= abs t}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!k. real_integral (:real)
          (\t. if a <= abs t /\ abs t <= a + &k then g t else &0) =
        (G(a + &k) - G a) + (G(--a) - G(--a - &k))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
    MATCH_MP_TAC IMPROPER_TRUNC_INTEGRAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\k t. if a <= abs t /\ abs t <= a + &k then (g:real->real) t else &0`;
    `\t. if a <= abs t then (g:real->real) t else &0`; `(:real)`]
   REAL_MONOTONE_CONVERGENCE_INCREASING) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[real_integrable_on] THEN
      EXISTS_TAC `((G:real->real)(a + &k) - G a) + (G(--a) - G(--a - &k))` THEN
      MATCH_MP_TAC IMPROPER_TRUNC_INTEGRAL THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_UNIV] THEN
      REPEAT GEN_TAC THEN REWRITE_TAC[GSYM REAL_OF_NUM_SUC] THEN
      REPEAT COND_CASES_TAC THEN ASM_SIMP_TAC[REAL_LE_REFL] THEN
      ASM_REAL_ARITH_TAC;
      REWRITE_TAC[IN_UNIV] THEN
      GEN_TAC THEN MATCH_MP_TAC IMPROPER_TRUNC_POINTWISE THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[SIMPLE_IMAGE] THEN
      MATCH_MP_TAC REAL_CONVERGENT_IMP_BOUNDED THEN
      EXISTS_TAC `((l:real) - G(a:real)) + (G(--a) - m)` THEN
      MATCH_MP_TAC IMPROPER_TRUNC_LIMIT THEN ASM_REWRITE_TAC[]];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`g:real->real`; `G:real->real`; `a:real`; `l:real`; `m:real`]
    IMPROPER_INTEGRAL_LIMIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN CONJ_TAC THENL
   [ONCE_REWRITE_TAC[GSYM ABSOLUTELY_REAL_INTEGRABLE_RESTRICT_UNIV] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    MATCH_MP_TAC NONNEGATIVE_ABSOLUTELY_REAL_INTEGRABLE THEN
    ASM_REWRITE_TAC[IN_UNIV] THEN GEN_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[REAL_LE_REFL];
    ONCE_REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_RESTRICT_UNIV] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM]]);;

let IMPROPER_INTEGRAL_DOMINATED = prove
 (`!g G h a l m.
     &0 <= a /\ (!t. a <= abs t ==> (G has_real_derivative g t) (atreal t)) /\
     h real_integrable_on (:real) /\ (!t. &0 <= h t) /\
     (!t. a <= abs t ==> abs(g t) <= h t) /\
     (G ---> l) at_posinfinity /\ (G ---> m) at_neginfinity
     ==> g absolutely_real_integrable_on {t | a <= abs t} /\
         (g has_real_integral ((l - G a) + (G(--a) - m))) {t | a <= abs t}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\k t. if a <= abs t /\ abs t <= a + &k then (g:real->real) t else &0`;
    `\t. if a <= abs t then (g:real->real) t else &0`; `h:real->real`;
    `(:real)`]
   REAL_DOMINATED_CONVERGENCE) THEN
  REWRITE_TAC[IN_UNIV] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[real_integrable_on] THEN
      EXISTS_TAC `((G:real->real)(a + &k) - G a) + (G(--a) - G(--a - &k))` THEN
      MATCH_MP_TAC IMPROPER_TRUNC_INTEGRAL THEN ASM_REWRITE_TAC[];
      REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[REAL_ABS_0];
      GEN_TAC THEN MATCH_MP_TAC IMPROPER_TRUNC_POINTWISE THEN
      ASM_REWRITE_TAC[]];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`g:real->real`; `G:real->real`; `a:real`; `l:real`; `m:real`]
    IMPROPER_INTEGRAL_LIMIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN CONJ_TAC THENL
   [ONCE_REWRITE_TAC[GSYM ABSOLUTELY_REAL_INTEGRABLE_RESTRICT_UNIV] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN
    MATCH_MP_TAC ABSOLUTELY_REAL_INTEGRABLE_INTEGRABLE_BOUND THEN
    EXISTS_TAC `h:real->real` THEN ASM_REWRITE_TAC[IN_UNIV] THEN
    GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[REAL_ABS_0];
    ONCE_REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_RESTRICT_UNIV] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM]]);;

(* ------------------------------------------------------------------------- *)
(* Limits at infinity through t = inv s, and atn of the inverse.             *)
(* ------------------------------------------------------------------------- *)

let REALLIM_POSINFINITY_INV = prove
 (`!f g l B. (g ---> l) (atreal (&0)) /\ (!t. B <= t ==> f t = g(inv t))
             ==> (f ---> l) at_posinfinity`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC `\t. (g:real->real)(inv t)` THEN CONJ_TAC THENL
   [REWRITE_TAC[EVENTUALLY_AT_POSINFINITY] THEN EXISTS_TAC `B:real` THEN
    REWRITE_TAC[real_ge] THEN ASM_MESON_TAC[];
    MATCH_MP_TAC REALLIM_ZERO_POSINFINITY THEN
    ASM_REWRITE_TAC[REAL_INV_DIV; REAL_DIV_1; ETA_AX]]);;

let REALLIM_NEGINFINITY_INV = prove
 (`!f g l B. (g ---> l) (atreal (&0)) /\ (!t. t <= B ==> f t = g(inv t))
             ==> (f ---> l) at_neginfinity`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC `\t. (g:real->real)(inv t)` THEN CONJ_TAC THENL
   [REWRITE_TAC[EVENTUALLY_AT_NEGINFINITY] THEN EXISTS_TAC `B:real` THEN
    ASM_MESON_TAC[];
    MATCH_MP_TAC REALLIM_ZERO_NEGINFINITY THEN
    ASM_REWRITE_TAC[REAL_INV_DIV; REAL_DIV_1; ETA_AX]]);;

let REALLIM_ATREAL_DIFFERENTIABLE = prove
 (`!f l x. f real_differentiable atreal x /\ f x = l
           ==> (f ---> l) (atreal x)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[GSYM REAL_CONTINUOUS_ATREAL] THEN
  MATCH_MP_TAC REAL_DIFFERENTIABLE_IMP_CONTINUOUS_ATREAL THEN
  ASM_REWRITE_TAC[]);;

let ATN_INV_POS = prove
 (`!u. &0 < u ==> atn u = pi / &2 - atn(inv u)`,
  REPEAT STRIP_TAC THEN MP_TAC(SPEC `inv u` ATN_INV) THEN
  ASM_REWRITE_TAC[REAL_LT_INV_EQ; REAL_INV_INV] THEN REAL_ARITH_TAC);;

let ATN_INV_NEG = prove
 (`!u. u < &0 ==> atn u = --(pi / &2) - atn(inv u)`,
  REPEAT STRIP_TAC THEN MP_TAC(SPEC `--u` ATN_INV_POS) THEN
  ASM_REWRITE_TAC[REAL_NEG_GT0; ATN_NEG; REAL_INV_NEG] THEN REAL_ARITH_TAC);;

let ATN_SHIFT_INV_POS = prove
 (`!b x t. &0 < b /\ x < t /\ &0 < t
           ==> atn((t - x) / b) =
               pi / &2 - atn((b * inv t) / (&1 - x * inv t))`,
  REPEAT STRIP_TAC THEN MP_TAC(SPEC `(t - x) / b` ATN_INV_POS) THEN
  ANTS_TAC THENL [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `~(t = &0) /\ ~(b = &0) /\ ~(t - x = &0)` MP_TAC THENL
   [ASM_REAL_ARITH_TAC; CONV_TAC REAL_FIELD]);;

let ATN_SHIFT_INV_NEG = prove
 (`!b x t. &0 < b /\ t < x /\ t < &0
           ==> atn((t - x) / b) =
               --(pi / &2) - atn((b * inv t) / (&1 - x * inv t))`,
  REPEAT STRIP_TAC THEN MP_TAC(SPEC `(t - x) / b` ATN_INV_NEG) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_MUL_LZERO] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `~(t = &0) /\ ~(b = &0) /\ ~(t - x = &0)` MP_TAC THENL
   [ASM_REAL_ARITH_TAC; CONV_TAC REAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* A nonnegative function with an antiderivative on the whole line.          *)
(* ------------------------------------------------------------------------- *)

let IMPROPER_INTEGRAL_POS_UNIV = prove
 (`!g G l m.
     (!t. (G has_real_derivative g t) (atreal t)) /\ (!t. &0 <= g t) /\
     (G ---> l) at_posinfinity /\ (G ---> m) at_neginfinity
     ==> g absolutely_real_integrable_on (:real) /\
         (g has_real_integral (l - m)) (:real)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`g:real->real`; `G:real->real`; `&0`; `l:real`; `m:real`]
    IMPROPER_INTEGRAL_POS) THEN
  ASM_REWRITE_TAC[REAL_LE_REFL; REAL_ABS_POS; REAL_NEG_0; UNIV_GSPEC] THEN
  REWRITE_TAC[REAL_ARITH `(l - a) + (a - m) = l - m`]);;

(* ------------------------------------------------------------------------- *)
(* The Cauchy density inv(b^2 + (x - t)^2) has integral pi / b.              *)
(* ------------------------------------------------------------------------- *)

let CAUCHY_ANTIDERIVATIVE = prove
 (`!b x t. &0 < b
           ==> ((\t. atn((t - x) / b) / b) has_real_derivative
                inv(b pow 2 + (x - t) pow 2)) (atreal t)`,
  REPEAT STRIP_TAC THEN REAL_DIFF_TAC THEN
  SUBGOAL_THEN `~(b = &0) /\ ~(b pow 2 + (x - t) pow 2 = &0)` MP_TAC THENL
   [ASM_SIMP_TAC[SUM_SQUARES_NZ; REAL_LT_IMP_NZ] THEN
    ONCE_REWRITE_TAC[REAL_ADD_SYM] THEN ASM_SIMP_TAC[SUM_SQUARES_NZ];
    CONV_TAC REAL_FIELD]);;

let CAUCHY_LIMIT_POS = prove
 (`!b x. &0 < b
         ==> ((\t. atn((t - x) / b) / b) ---> pi / (&2 * b)) at_posinfinity`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REALLIM_POSINFINITY_INV THEN
  EXISTS_TAC `\s. (pi / &2 - atn((b * s) / (&1 - x * s))) / b` THEN
  EXISTS_TAC `abs x + &1` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REALLIM_ATREAL_DIFFERENTIABLE THEN CONJ_TAC THENL
     [REAL_DIFFERENTIABLE_TAC THEN REWRITE_TAC[] THEN REAL_ARITH_TAC;
      REWRITE_TAC[REAL_MUL_RZERO; REAL_SUB_RZERO; real_div; REAL_MUL_LZERO;
                  ATN_0] THEN
      UNDISCH_TAC `&0 < b` THEN CONV_TAC REAL_FIELD];
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC ATN_SHIFT_INV_POS THEN ASM_REAL_ARITH_TAC]);;

let CAUCHY_LIMIT_NEG = prove
 (`!b x. &0 < b
         ==> ((\t. atn((t - x) / b) / b) ---> --(pi / (&2 * b)))
             at_neginfinity`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REALLIM_NEGINFINITY_INV THEN
  EXISTS_TAC `\s. (--(pi / &2) - atn((b * s) / (&1 - x * s))) / b` THEN
  EXISTS_TAC `--(abs x + &1)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REALLIM_ATREAL_DIFFERENTIABLE THEN CONJ_TAC THENL
     [REAL_DIFFERENTIABLE_TAC THEN REWRITE_TAC[] THEN REAL_ARITH_TAC;
      REWRITE_TAC[REAL_MUL_RZERO; REAL_SUB_RZERO; real_div; REAL_MUL_LZERO;
                  ATN_0] THEN
      UNDISCH_TAC `&0 < b` THEN CONV_TAC REAL_FIELD];
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC ATN_SHIFT_INV_NEG THEN ASM_REAL_ARITH_TAC]);;

let CAUCHY_INTEGRAL = prove
 (`!b x. &0 < b
         ==> (\t. inv(b pow 2 + (x - t) pow 2))
               absolutely_real_integrable_on (:real) /\
             ((\t. inv(b pow 2 + (x - t) pow 2)) has_real_integral (pi / b))
               (:real)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`\t. inv(b pow 2 + (x - t) pow 2)`;
                 `\t. atn((t - x) / b) / b`;
                 `pi / (&2 * b)`; `--(pi / (&2 * b))`]
    IMPROPER_INTEGRAL_POS_UNIV) THEN
  ASM_SIMP_TAC[CAUCHY_ANTIDERIVATIVE; CAUCHY_LIMIT_POS; CAUCHY_LIMIT_NEG] THEN
  ANTS_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC REAL_LE_INV THEN
    MATCH_MP_TAC REAL_LE_ADD THEN REWRITE_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(b ==> c) ==> a /\ b ==> a /\ c`) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  UNDISCH_TAC `&0 < b` THEN CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The square of the shifted conjugate Poisson kernel has integral           *)
(* pi / (2 e), so the velocity squared has integral pi K^2 / (2 b^3).       *)
(* ------------------------------------------------------------------------- *)

let SQ_POISSON_ANTIDERIVATIVE = prove
 (`!e x0 t. &0 < e
            ==> ((\t. atn((t - x0) / e) / (&2 * e) -
                      (t - x0) / (&2 * (e pow 2 + (t - x0) pow 2)))
                 has_real_derivative
                 ((t - x0) / (e pow 2 + (t - x0) pow 2)) pow 2) (atreal t)`,
  REPEAT STRIP_TAC THEN REAL_DIFF_TAC THEN
  SUBGOAL_THEN `~(e = &0) /\ ~(e pow 2 + (t - x0) pow 2 = &0)` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN ONCE_REWRITE_TAC[REAL_ADD_SYM] THEN
    ASM_SIMP_TAC[SUM_SQUARES_NZ];
    CONV_TAC REAL_FIELD]);;

let SQ_POISSON_LIMIT_POS = prove
 (`!e x0. &0 < e
          ==> ((\t. atn((t - x0) / e) / (&2 * e) -
                    (t - x0) / (&2 * (e pow 2 + (t - x0) pow 2)))
               ---> pi / (&4 * e)) at_posinfinity`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REALLIM_POSINFINITY_INV THEN
  EXISTS_TAC `\s. (pi / &2 - atn((e * s) / (&1 - x0 * s))) / (&2 * e) -
                  (s - x0 * s pow 2) /
                  (&2 * (e pow 2 * s pow 2 + (&1 - x0 * s) pow 2))` THEN
  EXISTS_TAC `abs x0 + &1` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REALLIM_ATREAL_DIFFERENTIABLE THEN CONJ_TAC THENL
     [REAL_DIFFERENTIABLE_TAC THEN REWRITE_TAC[] THEN REAL_ARITH_TAC;
      REWRITE_TAC[REAL_MUL_RZERO; REAL_SUB_RZERO; real_div; REAL_MUL_LZERO;
                  ATN_0] THEN
      UNDISCH_TAC `&0 < e` THEN CONV_TAC REAL_FIELD];
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `atn((t - x0) / e) = pi / &2 - atn((e * inv t) / (&1 - x0 * inv t))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC ATN_SHIFT_INV_POS THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    AP_TERM_TAC THEN
    SUBGOAL_THEN `~(t = &0) /\ ~(e pow 2 + (t - x0) pow 2 = &0)` MP_TAC THENL
     [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ONCE_REWRITE_TAC[REAL_ADD_SYM] THEN ASM_SIMP_TAC[SUM_SQUARES_NZ];
      CONV_TAC REAL_FIELD]]);;

let SQ_POISSON_LIMIT_NEG = prove
 (`!e x0. &0 < e
          ==> ((\t. atn((t - x0) / e) / (&2 * e) -
                    (t - x0) / (&2 * (e pow 2 + (t - x0) pow 2)))
               ---> --(pi / (&4 * e))) at_neginfinity`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REALLIM_NEGINFINITY_INV THEN
  EXISTS_TAC `\s. (--(pi / &2) - atn((e * s) / (&1 - x0 * s))) / (&2 * e) -
                  (s - x0 * s pow 2) /
                  (&2 * (e pow 2 * s pow 2 + (&1 - x0 * s) pow 2))` THEN
  EXISTS_TAC `--(abs x0 + &1)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REALLIM_ATREAL_DIFFERENTIABLE THEN CONJ_TAC THENL
     [REAL_DIFFERENTIABLE_TAC THEN REWRITE_TAC[] THEN REAL_ARITH_TAC;
      REWRITE_TAC[REAL_MUL_RZERO; REAL_SUB_RZERO; real_div; REAL_MUL_LZERO;
                  ATN_0] THEN
      UNDISCH_TAC `&0 < e` THEN CONV_TAC REAL_FIELD];
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `atn((t - x0) / e) = --(pi / &2) - atn((e * inv t) / (&1 - x0 * inv t))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC ATN_SHIFT_INV_NEG THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    AP_TERM_TAC THEN
    SUBGOAL_THEN `~(t = &0) /\ ~(e pow 2 + (t - x0) pow 2 = &0)` MP_TAC THENL
     [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ONCE_REWRITE_TAC[REAL_ADD_SYM] THEN ASM_SIMP_TAC[SUM_SQUARES_NZ];
      CONV_TAC REAL_FIELD]]);;

let SQ_POISSON_INTEGRAL = prove
 (`!e x0. &0 < e
          ==> (\t. ((t - x0) / (e pow 2 + (t - x0) pow 2)) pow 2)
                absolutely_real_integrable_on (:real) /\
              ((\t. ((t - x0) / (e pow 2 + (t - x0) pow 2)) pow 2)
                 has_real_integral (pi / (&2 * e))) (:real)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`\t. ((t - x0) / (e pow 2 + (t - x0) pow 2)) pow 2`;
                 `\t. atn((t - x0) / e) / (&2 * e) -
                      (t - x0) / (&2 * (e pow 2 + (t - x0) pow 2))`;
                 `pi / (&4 * e)`; `--(pi / (&4 * e))`]
    IMPROPER_INTEGRAL_POS_UNIV) THEN
  ASM_SIMP_TAC[SQ_POISSON_ANTIDERIVATIVE; SQ_POISSON_LIMIT_POS;
               SQ_POISSON_LIMIT_NEG; REAL_LE_POW_2] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  UNDISCH_TAC `&0 < e` THEN CONV_TAC REAL_FIELD);;

(* PDE.Analysis.integral_sq_conjugate_poisson. *)
let INTEGRAL_SQ_CONJUGATE_POISSON = prove
 (`!e. &0 < e
       ==> lean_integral (:real) (\x. (x / (e pow 2 + x pow 2)) pow 2) =
           pi / (&2 * e)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LEAN_INTEGRAL_EQ THEN
  MP_TAC(SPECL [`e:real`; `&0`] SQ_POISSON_INTEGRAL) THEN
  ASM_REWRITE_TAC[REAL_SUB_RZERO]);;

let GCLM_VELOCITY_SQ_SHIFT = prove
 (`!K b0 t x0.
     &0 < gclm_height K b0 t
     ==> (\x. gclm_velocity K b0 (x - x0) t pow 2) =
         (\x. (K / gclm_height K b0 t) pow 2 *
              ((x - x0) / (gclm_height K b0 t pow 2 + (x - x0) pow 2)) pow 2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; gclm_velocity] THEN
  SPEC_TAC(`gclm_height K b0 t`,`h:real`) THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(h = &0) /\ ~((x - x0) pow 2 + h pow 2 = &0)` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_NZ; SUM_SQUARES_NZ]; CONV_TAC REAL_FIELD]);;

let GCLM_INTEGRAL_SQ_VELOCITY_SHIFT = prove
 (`!K b0 t x0.
     &0 < gclm_height K b0 t
     ==> (\x. gclm_velocity K b0 (x - x0) t pow 2)
           absolutely_real_integrable_on (:real) /\
         ((\x. gclm_velocity K b0 (x - x0) t pow 2) has_real_integral
          ((pi * K pow 2) / (&2 * gclm_height K b0 t pow 3))) (:real)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GCLM_VELOCITY_SQ_SHIFT] THEN
  MP_TAC(SPECL [`gclm_height K b0 t`; `x0:real`] SQ_POISSON_INTEGRAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC ABSOLUTELY_REAL_INTEGRABLE_LMUL THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN
     `(pi * K pow 2) / (&2 * gclm_height K b0 t pow 3) =
      (K / gclm_height K b0 t) pow 2 * pi / (&2 * gclm_height K b0 t)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC(REAL_FIELD
       `~(h = &0)
        ==> (pi * K pow 2) / (&2 * h pow 3) = (K / h) pow 2 * pi / (&2 * h)`) THEN
      ASM_SIMP_TAC[REAL_LT_IMP_NZ];
      MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL THEN ASM_REWRITE_TAC[]]]);;

(* GeneralizedCLM.integral_sq_velocity. *)
let GCLM_INTEGRAL_SQ_VELOCITY = prove
 (`!K b0 t.
     &0 < gclm_height K b0 t
     ==> (\x. gclm_velocity K b0 x t pow 2)
           absolutely_real_integrable_on (:real) /\
         lean_integral (:real) (\x. gclm_velocity K b0 x t pow 2) =
         (pi * K pow 2) / (&2 * gclm_height K b0 t pow 3)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`K:real`; `b0:real`; `t:real`; `&0`]
    GCLM_INTEGRAL_SQ_VELOCITY_SHIFT) THEN
  ASM_REWRITE_TAC[REAL_SUB_RZERO] THEN MESON_TAC[LEAN_INTEGRAL_EQ]);;

let GCLM_TRANSLATE_INTEGRAL_SQ_VELOCITY = prove
 (`!K b0 x0 t.
     &0 < K /\ t < (&8 * b0 pow 3) / (&3 * K)
     ==> (\x. degregorio_velocity
                (degregorio_translate (gclm_fields K b0) x0) x t pow 2)
           absolutely_real_integrable_on (:real) /\
         lean_integral (:real)
           (\x. degregorio_velocity
                  (degregorio_translate (gclm_fields K b0) x0) x t pow 2) =
         (&4 * pi * K) / &3 * ode_solution (&2) ((&3 * K) / (&8 * b0 pow 3)) t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < b0 pow 3 - (&3 * K * t) / &8` ASSUME_TAC THENL
   [MATCH_MP_TAC GCLM_CUBE_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < gclm_height K b0 t` ASSUME_TAC THENL
   [MATCH_MP_TAC GCLM_HEIGHT_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[GCLM_SOLUTION_TWO_EQ] THEN REWRITE_TAC[GCLM_TRANSLATE] THEN
  MP_TAC(SPECL [`K:real`; `b0:real`; `t:real`; `x0:real`]
    GCLM_INTEGRAL_SQ_VELOCITY_SHIFT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `(pi * K pow 2) / (&2 * gclm_height K b0 t pow 3)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC LEAN_INTEGRAL_EQ THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC(REAL_FIELD
     `~(h = &0)
      ==> (pi * K pow 2) / (&2 * h pow 3) =
          (&4 * pi * K) / &3 * (&3 * K) / (&8 * h pow 3)`) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ]]);;

(* ------------------------------------------------------------------------- *)
(* The principal value of the derivative of the Poisson kernel, from the     *)
(* primitive a/2 (log t^2 - log D) + k atn((t - x)/b) + c (t - 2x)/D of the  *)
(* truncated integrand, where D = b^2 + (x - t)^2.                           *)
(* ------------------------------------------------------------------------- *)

let SQ_ADD_SQ_POS = prove
 (`!b y. &0 < b ==> &0 < b pow 2 + y pow 2`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `&0 < x /\ &0 <= y ==> &0 < x + y`) THEN
  ASM_SIMP_TAC[REAL_POW_LT; REAL_LE_POW_2]);;

let LOG_SHIFT_INV = prove
 (`!b x t. &0 < b /\ ~(t = &0)
           ==> log(t pow 2) - log(b pow 2 + (x - t) pow 2) =
               --log(b pow 2 * inv t pow 2 + (&1 - x * inv t) pow 2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `b pow 2 * inv t pow 2 + (&1 - x * inv t) pow 2 =
    (b pow 2 + (x - t) pow 2) * inv(t pow 2)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `~(t = &0)` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < b pow 2 + (x - t) pow 2 /\ &0 < t pow 2`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQ_ADD_SQ_POS; REAL_LT_POW_2]; ALL_TAC] THEN
  ASM_SIMP_TAC[LOG_MUL; REAL_LT_INV_EQ; LOG_INV] THEN REAL_ARITH_TAC);;

let DERIV_POISSON_PV_PRIMITIVE = prove
 (`!b x t.
     &0 < b /\ ~(t = &0)
     ==> ((\t. (--(&2 * b * x) / (b pow 2 + x pow 2) pow 2) / &2 *
               (log(t pow 2) - log(b pow 2 + (x - t) pow 2)) +
               (b pow 2 - x pow 2) / (b pow 2 + x pow 2) pow 2 *
               atn((t - x) / b) +
               b / (b pow 2 + x pow 2) * (t - &2 * x) /
               (b pow 2 + (x - t) pow 2))
          has_real_derivative
          (--(&2 * b * (x - t)) / (b pow 2 + (x - t) pow 2) pow 2) / t)
         (atreal t)`,
  REPEAT STRIP_TAC THEN REAL_DIFF_TAC THEN
  SUBGOAL_THEN `&0 < t pow 2 /\ &0 < b pow 2 + (x - t) pow 2`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_POW_2; SQ_ADD_SQ_POS]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `~(t = &0) /\ ~(b = &0) /\ ~(b pow 2 + x pow 2 = &0) /\
    ~(b pow 2 + (x - t) pow 2 = &0)`
  MP_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_NZ; SQ_ADD_SQ_POS]; CONV_TAC REAL_FIELD]);;

let PV_PRIMITIVE_LIMIT_POS = prove
 (`!a k c b x.
     &0 < b
     ==> ((\t. a / &2 * (log(t pow 2) - log(b pow 2 + (x - t) pow 2)) +
               k * atn((t - x) / b) +
               c * (t - &2 * x) / (b pow 2 + (x - t) pow 2))
          ---> k * pi / &2) at_posinfinity`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REALLIM_POSINFINITY_INV THEN
  EXISTS_TAC
   `\s. a / &2 * --log(b pow 2 * s pow 2 + (&1 - x * s) pow 2) +
        k * (pi / &2 - atn((b * s) / (&1 - x * s))) +
        c * (s - &2 * x * s pow 2) /
        (b pow 2 * s pow 2 + (&1 - x * s) pow 2)` THEN
  EXISTS_TAC `abs x + &1` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REALLIM_ATREAL_DIFFERENTIABLE THEN CONJ_TAC THENL
     [REAL_DIFFERENTIABLE_TAC THEN REWRITE_TAC[] THEN REAL_ARITH_TAC;
      REWRITE_TAC[] THEN
      SUBGOAL_THEN `b pow 2 * &0 pow 2 + (&1 - x * &0) pow 2 = &1`
      SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[LOG_1; REAL_NEG_0; REAL_MUL_RZERO; real_div;
                  REAL_MUL_LZERO; ATN_0] THEN
      REAL_ARITH_TAC];
    X_GEN_TAC `t:real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(t = &0)` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[LOG_SHIFT_INV] THEN
    SUBGOAL_THEN
     `atn((t - x) / b) = pi / &2 - atn((b * inv t) / (&1 - x * inv t))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC ATN_SHIFT_INV_POS THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `~(t = &0) /\ ~(b pow 2 + (x - t) pow 2 = &0)` MP_TAC THENL
     [ASM_SIMP_TAC[SQ_ADD_SQ_POS; REAL_LT_IMP_NZ]; CONV_TAC REAL_FIELD]]);;

let PV_PRIMITIVE_LIMIT_NEG = prove
 (`!a k c b x.
     &0 < b
     ==> ((\t. a / &2 * (log(t pow 2) - log(b pow 2 + (x - t) pow 2)) +
               k * atn((t - x) / b) +
               c * (t - &2 * x) / (b pow 2 + (x - t) pow 2))
          ---> --(k * pi / &2)) at_neginfinity`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REALLIM_NEGINFINITY_INV THEN
  EXISTS_TAC
   `\s. a / &2 * --log(b pow 2 * s pow 2 + (&1 - x * s) pow 2) +
        k * (--(pi / &2) - atn((b * s) / (&1 - x * s))) +
        c * (s - &2 * x * s pow 2) /
        (b pow 2 * s pow 2 + (&1 - x * s) pow 2)` THEN
  EXISTS_TAC `--(abs x + &1)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REALLIM_ATREAL_DIFFERENTIABLE THEN CONJ_TAC THENL
     [REAL_DIFFERENTIABLE_TAC THEN REWRITE_TAC[] THEN REAL_ARITH_TAC;
      REWRITE_TAC[] THEN
      SUBGOAL_THEN `b pow 2 * &0 pow 2 + (&1 - x * &0) pow 2 = &1`
      SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[LOG_1; REAL_NEG_0; REAL_MUL_RZERO; real_div;
                  REAL_MUL_LZERO; ATN_0] THEN
      REAL_ARITH_TAC];
    X_GEN_TAC `t:real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(t = &0)` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[LOG_SHIFT_INV] THEN
    SUBGOAL_THEN
     `atn((t - x) / b) =
      --(pi / &2) - atn((b * inv t) / (&1 - x * inv t))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC ATN_SHIFT_INV_NEG THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `~(t = &0) /\ ~(b pow 2 + (x - t) pow 2 = &0)` MP_TAC THENL
     [ASM_SIMP_TAC[SQ_ADD_SQ_POS; REAL_LT_IMP_NZ]; CONV_TAC REAL_FIELD]]);;

let TWO_MUL_ABS_LE_SUM_SQUARES = prove
 (`!b y. &0 < b ==> abs(&2 * b * y) <= b pow 2 + y pow 2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < b ==> abs b = b`] THEN
  MP_TAC(SPEC `y:real` REAL_POW2_ABS) THEN
  MP_TAC(SPEC `b - abs y` REAL_LE_POW_2) THEN REAL_ARITH_TAC);;

let DERIV_POISSON_DIV_BOUND = prove
 (`!b x d t.
     &0 < b /\ &0 < d /\ d <= abs t
     ==> abs((--(&2 * b * (x - t)) / (b pow 2 + (x - t) pow 2) pow 2) / t)
         <= inv d * inv(b pow 2 + (x - t) pow 2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < b pow 2 + (x - t) pow 2` MP_TAC THENL
   [ASM_SIMP_TAC[SQ_ADD_SQ_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `abs(--(&2 * b * (x - t))) <= b pow 2 + (x - t) pow 2`
  MP_TAC THENL
   [REWRITE_TAC[REAL_ABS_NEG] THEN
    MATCH_MP_TAC TWO_MUL_ABS_LE_SUM_SQUARES THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SPEC_TAC(`--(&2 * b * (x - t))`,`n:real`) THEN
  SPEC_TAC(`b pow 2 + (x - t) pow 2`,`h:real`) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < abs t` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_DIV; REAL_ABS_POW] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < h ==> abs h = h`] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `inv h * inv(abs t)` THEN CONJ_TAC THENL
   [SUBGOAL_THEN `abs n / h pow 2 / abs t = (abs n / h) * inv h * inv(abs t)`
    SUBST1_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`&0 < h`; `&0 < abs t`] THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_MUL_LID];
      MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THEN MATCH_MP_TAC REAL_LE_INV THEN
      ASM_REAL_ARITH_TAC];
    GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC]]);;

let REAL_NEGLIGIBLE_ABS_LE_LT = prove
 (`!d. real_negligible({t | d <= abs t} DIFF {t | d < abs t} UNION
                       {t | d < abs t} DIFF {t | d <= abs t})`,
  GEN_TAC THEN MATCH_MP_TAC REAL_NEGLIGIBLE_SUBSET THEN
  EXISTS_TAC `{d:real, --d}` THEN
  SIMP_TAC[REAL_NEGLIGIBLE_FINITE; FINITE_INSERT; FINITE_EMPTY] THEN
  REWRITE_TAC[SUBSET; IN_UNION; IN_DIFF; IN_ELIM_THM; IN_INSERT;
              NOT_IN_EMPTY] THEN
  GEN_TAC THEN REAL_ARITH_TAC);;

let ABSOLUTELY_REAL_INTEGRABLE_SPIKE_SET = prove
 (`!f s t. real_negligible(s DIFF t UNION t DIFF s) /\
           f absolutely_real_integrable_on s
           ==> f absolutely_real_integrable_on t`,
  REWRITE_TAC[absolutely_real_integrable_on] THEN
  MESON_TAC[REAL_INTEGRABLE_SPIKE_SET]);;

let PV_PRIMITIVE_TRUNC_INTEGRAL = prove
 (`!g a k c b x d.
     &0 < b /\ &0 < d /\
     (!t. ~(t = &0)
          ==> ((\t. a / &2 * (log(t pow 2) - log(b pow 2 + (x - t) pow 2)) +
                    k * atn((t - x) / b) +
                    c * (t - &2 * x) / (b pow 2 + (x - t) pow 2))
               has_real_derivative g t) (atreal t)) /\
     (!t. d <= abs t ==> abs(g t) <= inv d * inv(b pow 2 + (x - t) pow 2))
     ==> g absolutely_real_integrable_on {t | d < abs t} /\
         (g has_real_integral
          (k * pi +
           a / &2 * (log(b pow 2 + (x - d) pow 2) -
                     log(b pow 2 + (x - --d) pow 2)) +
           k * (atn((--d - x) / b) - atn((d - x) / b)) +
           c * ((--d - &2 * x) / (b pow 2 + (x - --d) pow 2) -
                (d - &2 * x) / (b pow 2 + (x - d) pow 2))))
         {t | d < abs t}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`g:real->real`;
    `\t. a / &2 * (log(t pow 2) - log(b pow 2 + (x - t) pow 2)) +
         k * atn((t - x) / b) +
         c * (t - &2 * x) / (b pow 2 + (x - t) pow 2)`;
    `\t. inv d * inv(b pow 2 + (x - t) pow 2)`;
    `d:real`; `k * pi / &2`; `--(k * pi / &2)`]
   IMPROPER_INTEGRAL_DOMINATED) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_INTEGRABLE_LMUL THEN
      MATCH_MP_TAC ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE THEN
      ASM_SIMP_TAC[CAUCHY_INTEGRAL];
      X_GEN_TAC `t:real` THEN MATCH_MP_TAC REAL_LE_MUL THEN
      CONJ_TAC THEN MATCH_MP_TAC REAL_LE_INV THEN
      MATCH_MP_TAC REAL_LT_IMP_LE THEN ASM_SIMP_TAC[SQ_ADD_SQ_POS];
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC PV_PRIMITIVE_LIMIT_POS THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC PV_PRIMITIVE_LIMIT_NEG THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(MP_TAC o MATCH_MP
   (MATCH_MP (REWRITE_RULE[IMP_CONJ] HAS_REAL_INTEGRAL_SPIKE_SET)
             (SPEC `d:real` REAL_NEGLIGIBLE_ABS_LE_LT))) THEN
  MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> q ==> p /\ r`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC ABSOLUTELY_REAL_INTEGRABLE_SPIKE_SET THEN
    EXISTS_TAC `{t | d <= abs t}` THEN
    ASM_REWRITE_TAC[REAL_NEGLIGIBLE_ABS_LE_LT];
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `(--d) pow 2 = d pow 2` SUBST1_TAC THENL
     [REAL_ARITH_TAC; REAL_ARITH_TAC]]);;

let PV_PHI_LIMIT = prove
 (`!a k c b x.
     &0 < b
     ==> ((\d. a / &2 * (log(b pow 2 + (x - d) pow 2) -
                         log(b pow 2 + (x - --d) pow 2)) +
               k * (atn((--d - x) / b) - atn((d - x) / b)) +
               c * ((--d - &2 * x) / (b pow 2 + (x - --d) pow 2) -
                    (d - &2 * x) / (b pow 2 + (x - d) pow 2)))
          ---> &0) (atreal (&0))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REALLIM_ATREAL_DIFFERENTIABLE THEN
  CONJ_TAC THENL
   [REAL_DIFFERENTIABLE_TAC THEN REWRITE_TAC[REAL_NEG_0; REAL_SUB_RZERO] THEN
    ASM_SIMP_TAC[SQ_ADD_SQ_POS; REAL_LT_IMP_NZ];
    REWRITE_TAC[REAL_NEG_0] THEN REAL_ARITH_TAC]);;

let HAS_HILBERT_PV_FROM_PRIMITIVE = prove
 (`!f a k c b x.
     &0 < b /\
     (!t. ~(t = &0)
          ==> ((\t. a / &2 * (log(t pow 2) - log(b pow 2 + (x - t) pow 2)) +
                    k * atn((t - x) / b) +
                    c * (t - &2 * x) / (b pow 2 + (x - t) pow 2))
               has_real_derivative f(x - t) / t) (atreal t)) /\
     (!d t. &0 < d /\ d <= abs t
            ==> abs(f(x - t) / t) <= inv d * inv(b pow 2 + (x - t) pow 2))
     ==> has_hilbert_pv f x k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!d. &0 < d
        ==> (\t. f(x - t) / t) absolutely_real_integrable_on {t | d < abs t} /\
            ((\t. f(x - t) / t) has_real_integral
             (k * pi +
              a / &2 * (log(b pow 2 + (x - d) pow 2) -
                        log(b pow 2 + (x - --d) pow 2)) +
              k * (atn((--d - x) / b) - atn((d - x) / b)) +
              c * ((--d - &2 * x) / (b pow 2 + (x - --d) pow 2) -
                   (d - &2 * x) / (b pow 2 + (x - d) pow 2))))
            {t | d < abs t}`
  ASSUME_TAC THENL
   [X_GEN_TAC `d:real` THEN DISCH_TAC THEN
    MATCH_MP_TAC PV_PRIMITIVE_TRUNC_INTEGRAL THEN
    REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[has_hilbert_pv] THEN
  MATCH_MP_TAC REALLIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC
   `\d. inv pi *
        (k * pi +
         a / &2 * (log(b pow 2 + (x - d) pow 2) -
                   log(b pow 2 + (x - --d) pow 2)) +
         k * (atn((--d - x) / b) - atn((d - x) / b)) +
         c * ((--d - &2 * x) / (b pow 2 + (x - --d) pow 2) -
              (d - &2 * x) / (b pow 2 + (x - d) pow 2)))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[EVENTUALLY_WITHINREAL; IN_ELIM_THM] THEN
    EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_LT_01] THEN
    X_GEN_TAC `e:real` THEN STRIP_TAC THEN
    REWRITE_TAC[hilbert_truncation] THEN AP_TERM_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC LEAN_INTEGRAL_EQ THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC REALLIM_ATREAL_WITHINREAL THEN
    MATCH_MP_TAC(MESON[]
     `!f:real->real l l' net. (f ---> l') net /\ l' = l ==> (f ---> l) net`) THEN
    EXISTS_TAC `inv pi * (k * pi + &0)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REALLIM_LMUL THEN MATCH_MP_TAC REALLIM_ADD THEN
      REWRITE_TAC[REALLIM_CONST] THEN MATCH_MP_TAC PV_PHI_LIMIT THEN
      ASM_REWRITE_TAC[];
      MP_TAC PI_NZ THEN CONV_TAC REAL_FIELD]]);;

(* PDE.Analysis.hasHilbertPV_deriv_poisson. *)
let HAS_HILBERT_PV_DERIV_POISSON = prove
 (`!b x.
     &0 < b
     ==> has_hilbert_pv (\y. --(&2 * b * y) / (b pow 2 + y pow 2) pow 2) x
           ((b pow 2 - x pow 2) / (b pow 2 + x pow 2) pow 2)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(SPECL
   [`\y. --(&2 * b * y) / (b pow 2 + y pow 2) pow 2`;
    `--(&2 * b * x) / (b pow 2 + x pow 2) pow 2`;
    `(b pow 2 - x pow 2) / (b pow 2 + x pow 2) pow 2`;
    `b / (b pow 2 + x pow 2)`; `b:real`; `x:real`]
   HAS_HILBERT_PV_FROM_PRIMITIVE) THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC DERIV_POISSON_PV_PRIMITIVE THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC DERIV_POISSON_DIV_BOUND THEN
    ASM_REWRITE_TAC[]]);;

(* GeneralizedCLM.hasHilbertPV. *)
let GCLM_HAS_HILBERT_PV = prove
 (`!K b0 t x.
     &0 < gclm_height K b0 t
     ==> has_hilbert_pv (\y. gclm_vorticity K b0 y t) x
           (lean_deriv (\y. gclm_velocity K b0 y t) x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP GCLM_VORTICITY_EQ_DERIV_POISSON) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP GCLM_DERIV_VELOCITY th]) THEN
  MATCH_MP_TAC HAS_HILBERT_PV_CONST_MUL THEN
  MATCH_MP_TAC HAS_HILBERT_PV_DERIV_POISSON THEN ASM_REWRITE_TAC[]);;

(* GeneralizedCLM.hasHilbertPV_translate. *)
let GCLM_HAS_HILBERT_PV_TRANSLATE = prove
 (`!K b0 x0 t x.
     &0 < K /\ t < (&8 * b0 pow 3) / (&3 * K)
     ==> has_hilbert_pv
           (\y. degregorio_vorticity
                  (degregorio_translate (gclm_fields K b0) x0) y t) x
           (lean_deriv
              (\y. degregorio_velocity
                     (degregorio_translate (gclm_fields K b0) x0) y t) x)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC DEGREGORIO_HAS_HILBERT_PV_TRANSLATE THEN
  REWRITE_TAC[gclm_fields; degregorio_vorticity; degregorio_velocity] THEN
  MATCH_MP_TAC GCLM_HAS_HILBERT_PV THEN
  MATCH_MP_TAC GCLM_HEIGHT_POS THEN MATCH_MP_TAC GCLM_CUBE_POS THEN
  ASM_REWRITE_TAC[]);;

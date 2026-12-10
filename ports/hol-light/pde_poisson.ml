(* ========================================================================= *)
(* The Poisson-kernel Hilbert pairs (PDEAtlas                                *)
(* PDE/Analysis/Fourier/HilbertTransform/RealPair/Poisson.lean and           *)
(* .../Poisson/Derivative.lean), proved directly through Fourier transforms. *)
(*                                                                           *)
(* With Mathlib's normalization of the Fourier transform, the kernel         *)
(*   k(xi) = pi exp(-2 pi e |xi|)                                            *)
(* has inverse Fourier integral e/(e^2 + x^2), and hilbert_symbol * k has    *)
(* inverse Fourier integral x/(e^2 + x^2). Both integrals split into two     *)
(* half lines, where they are integrals of exp(-z t) with Re z > 0. The      *)
(* x-derivative pair uses the kernel                                         *)
(*   K(xi) = -2 pi^2 hilbert_symbol(xi) |xi| exp(-2 pi e |xi|)               *)
(* (that is 2 pi i xi k(xi)) and the integrals of t exp(-z t). Since k and K *)
(* are integrable and in L^2, IS_HILBERT_PAIR_DIRECT (pde_l2_hilbert.ml)     *)
(* turns these formulas into Hilbert pairs for the L^2 Hilbert transform.    *)
(* ========================================================================= *)

needs "Autoformalization/fourier_transform.ml";;

prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* Integrals of exp(-z t) and t exp(-z t) over t >= 0, for Re z > 0.         *)
(* ------------------------------------------------------------------------- *)

let EXP_NEG_DECAY = prove
 (`!r e. &0 < r /\ &0 < e
         ==> ?b. !a. a >= b
                     ==> exp(--(r * a)) < e /\ abs a * exp(--(r * a)) < e`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `1` POW_TIMES_EXP_NEG_LIMIT) THEN
  REWRITE_TAC[REALLIM_AT_POSINFINITY; REAL_POW_1; REAL_SUB_RZERO] THEN
  DISCH_THEN(MP_TAC o SPEC `r * e`) THEN ASM_SIMP_TAC[REAL_LT_MUL] THEN
  DISCH_THEN(X_CHOOSE_TAC `b0:real`) THEN
  EXISTS_TAC `(abs b0 + inv e) / r` THEN X_GEN_TAC `a:real` THEN
  ASM_SIMP_TAC[real_ge; REAL_LE_LDIV_EQ] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < inv e` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_LT_INV_EQ]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[REAL_EXP_NEG] THEN
    SUBGOAL_THEN `inv e < exp(r * a)` ASSUME_TAC THENL
     [MP_TAC(SPEC `r * a` REAL_EXP_LE_X) THEN
      MP_TAC(SPEC `b0:real` REAL_ABS_POS) THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_INV_INV] THEN
    MATCH_MP_TAC REAL_LT_INV2 THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPEC `r * a`) THEN ANTS_TAC THENL
     [REWRITE_TAC[real_ge] THEN MP_TAC(SPEC `b0:real` REAL_ABS_LE) THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_EXP] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < r ==> abs r = r`; GSYM REAL_MUL_ASSOC;
                 REAL_LT_LMUL_EQ]]);;

let LIM_CEXP_NEG_POSINF = prove
 (`!z. &0 < Re z ==> ((\a. cexp(--(z * Cx a))) --> Cx(&0)) at_posinfinity`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIM_AT_POSINFINITY] THEN
  X_GEN_TAC `d:real` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`Re z`; `d:real`] EXP_NEG_DECAY) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:real` THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `a:real` THEN
  MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
  REWRITE_TAC[dist; COMPLEX_SUB_RZERO; NORM_CEXP; RE_NEG; RE_MUL_CX] THEN
  SIMP_TAC[]);;

let LIM_T_CEXP_NEG_POSINF = prove
 (`!z. &0 < Re z
       ==> ((\a. Cx a * cexp(--(z * Cx a))) --> Cx(&0)) at_posinfinity`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIM_AT_POSINFINITY] THEN
  X_GEN_TAC `d:real` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`Re z`; `d:real`] EXP_NEG_DECAY) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:real` THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `a:real` THEN
  MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
  REWRITE_TAC[dist; COMPLEX_SUB_RZERO; COMPLEX_NORM_MUL; COMPLEX_NORM_CX;
              NORM_CEXP; RE_NEG; RE_MUL_CX] THEN
  SIMP_TAC[]);;

let HAS_INTEGRAL_CEXP_HALF_LINE = prove
 (`!z. &0 < Re z
       ==> ((\t. cexp(--(z * Cx(drop t)))) has_integral inv z)
           {t | &0 <= drop t}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(z = Cx(&0))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[RE_CX]) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b. &0 <= drop b
        ==> ((\t. cexp(--(z * Cx(drop t)))) has_integral
             inv z * (Cx(&1) - cexp(--(z * Cx(drop b)))))
            (interval[vec 0,b])`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
      [`\t. --(inv z * cexp(--(z * Cx(drop t))))`;
       `\t. cexp(--(z * Cx(drop t)))`;
       `vec 0:real^1`; `b:real^1`] FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
    ASM_REWRITE_TAC[DROP_VEC] THEN ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_AT_WITHIN THEN
      MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_REAL_COMPLEX THEN
      COMPLEX_DIFF_TAC THEN UNDISCH_TAC `~(z = Cx(&0))` THEN
      CONV_TAC COMPLEX_FIELD;
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[DROP_VEC; COMPLEX_MUL_RZERO; COMPLEX_NEG_0; CEXP_0] THEN
      CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  REWRITE_TAC[HAS_INTEGRAL_LIM_AT_POSINFINITY] THEN CONJ_TAC THENL
   [X_GEN_TAC `b:real^1` THEN ASM_CASES_TAC `&0 <= drop b` THENL
     [ASM_MESON_TAC[integrable_on];
      MATCH_MP_TAC INTEGRABLE_ON_NULL THEN
      REWRITE_TAC[CONTENT_EQ_0_1; DROP_VEC] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC LIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC `\a. inv z * (Cx(&1) - cexp(--(z * Cx a)))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[EVENTUALLY_AT_POSINFINITY] THEN EXISTS_TAC `&0` THEN
    X_GEN_TAC `a:real` THEN REWRITE_TAC[real_ge] THEN DISCH_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC INTEGRAL_UNIQUE THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `lift a`) THEN
    ASM_REWRITE_TAC[LIFT_DROP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\a. inv z * (Cx(&1) - cexp(--(z * Cx a)))) -->
     inv z * (Cx(&1) - Cx(&0))) at_posinfinity`
  MP_TAC THENL
   [MATCH_MP_TAC LIM_COMPLEX_LMUL THEN MATCH_MP_TAC LIM_SUB THEN
    ASM_SIMP_TAC[LIM_CONST; LIM_CEXP_NEG_POSINF];
    REWRITE_TAC[COMPLEX_SUB_RZERO; COMPLEX_MUL_RID]]);;

let HAS_INTEGRAL_T_CEXP_HALF_LINE = prove
 (`!z. &0 < Re z
       ==> ((\t. Cx(drop t) * cexp(--(z * Cx(drop t)))) has_integral
            inv(z pow 2))
           {t | &0 <= drop t}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(z = Cx(&0))` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[RE_CX]) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b. &0 <= drop b
        ==> ((\t. Cx(drop t) * cexp(--(z * Cx(drop t)))) has_integral
             inv(z pow 2) -
             inv z * (Cx(drop b) * cexp(--(z * Cx(drop b)))) -
             inv(z pow 2) * cexp(--(z * Cx(drop b))))
            (interval[vec 0,b])`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL
      [`\t. --((Cx(drop t) * inv z + inv(z pow 2)) *
               cexp(--(z * Cx(drop t))))`;
       `\t. Cx(drop t) * cexp(--(z * Cx(drop t)))`;
       `vec 0:real^1`; `b:real^1`] FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
    ASM_REWRITE_TAC[DROP_VEC] THEN ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_AT_WITHIN THEN
      MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_REAL_COMPLEX THEN
      COMPLEX_DIFF_TAC THEN UNDISCH_TAC `~(z = Cx(&0))` THEN
      CONV_TAC COMPLEX_FIELD;
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[DROP_VEC; COMPLEX_MUL_RZERO; COMPLEX_NEG_0; CEXP_0] THEN
      CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  REWRITE_TAC[HAS_INTEGRAL_LIM_AT_POSINFINITY] THEN CONJ_TAC THENL
   [X_GEN_TAC `b:real^1` THEN ASM_CASES_TAC `&0 <= drop b` THENL
     [ASM_MESON_TAC[integrable_on];
      MATCH_MP_TAC INTEGRABLE_ON_NULL THEN
      REWRITE_TAC[CONTENT_EQ_0_1; DROP_VEC] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC LIM_TRANSFORM_EVENTUALLY THEN
  EXISTS_TAC
   `\a. inv(z pow 2) - inv z * (Cx a * cexp(--(z * Cx a))) -
        inv(z pow 2) * cexp(--(z * Cx a))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[EVENTUALLY_AT_POSINFINITY] THEN EXISTS_TAC `&0` THEN
    X_GEN_TAC `a:real` THEN REWRITE_TAC[real_ge] THEN DISCH_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC INTEGRAL_UNIQUE THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `lift a`) THEN
    ASM_REWRITE_TAC[LIFT_DROP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\a. inv(z pow 2) - inv z * (Cx a * cexp(--(z * Cx a))) -
          inv(z pow 2) * cexp(--(z * Cx a))) -->
     inv(z pow 2) - inv z * Cx(&0) - inv(z pow 2) * Cx(&0)) at_posinfinity`
  MP_TAC THENL
   [MATCH_MP_TAC LIM_SUB THEN CONJ_TAC THENL
     [MATCH_MP_TAC LIM_SUB THEN REWRITE_TAC[LIM_CONST] THEN
      MATCH_MP_TAC LIM_COMPLEX_LMUL THEN ASM_SIMP_TAC[LIM_T_CEXP_NEG_POSINF];
      MATCH_MP_TAC LIM_COMPLEX_LMUL THEN ASM_SIMP_TAC[LIM_CEXP_NEG_POSINF]];
    REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_SUB_RZERO]]);;

(* ------------------------------------------------------------------------- *)
(* Inverse Fourier integrals of c(xi) exp(-r |xi|) and                       *)
(* c(xi) |xi| exp(-r |xi|), for c constant on each half line.                *)
(* ------------------------------------------------------------------------- *)

let HAS_INTEGRAL_TWO_HALF_LINES = prove
 (`!f g h:real^1->complex p m.
     (g has_integral p) {t | &0 <= drop t} /\
     (h has_integral m) {t | &0 <= drop t} /\
     (!t. &0 < drop t ==> f t = g t /\ f(--t) = h t)
     ==> (f has_integral (p + m)) (:real^1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(:real^1) = {t | &0 <= drop t} UNION IMAGE (--) {t | &0 <= drop t}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNIV; IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN
    X_GEN_TAC `x:real^1` THEN
    ASM_CASES_TAC `&0 <= drop x` THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `--x:real^1` THEN REWRITE_TAC[VECTOR_NEG_NEG; DROP_NEG] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_INTEGRAL_UNION THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HAS_INTEGRAL_SPIKE THEN
    MAP_EVERY EXISTS_TAC [`g:real^1->complex`; `{vec 0:real^1}`] THEN
    ASM_REWRITE_TAC[NEGLIGIBLE_SING; IN_DIFF; IN_ELIM_THM; IN_SING] THEN
    X_GEN_TAC `t:real^1` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:real^1`) THEN ANTS_TAC THENL
     [UNDISCH_TAC `~(t = vec 0:real^1)` THEN
      REWRITE_TAC[GSYM DROP_EQ; DROP_VEC] THEN ASM_REAL_ARITH_TAC;
      SIMP_TAC[]];
    REWRITE_TAC[GSYM HAS_INTEGRAL_REFLECT_GEN] THEN
    MATCH_MP_TAC HAS_INTEGRAL_SPIKE THEN
    MAP_EVERY EXISTS_TAC [`h:real^1->complex`; `{vec 0:real^1}`] THEN
    ASM_REWRITE_TAC[NEGLIGIBLE_SING; IN_DIFF; IN_ELIM_THM; IN_SING] THEN
    X_GEN_TAC `t:real^1` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:real^1`) THEN ANTS_TAC THENL
     [UNDISCH_TAC `~(t = vec 0:real^1)` THEN
      REWRITE_TAC[GSYM DROP_EQ; DROP_VEC] THEN ASM_REAL_ARITH_TAC;
      SIMP_TAC[]];
    MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN EXISTS_TAC `{vec 0:real^1}` THEN
    REWRITE_TAC[NEGLIGIBLE_SING; SUBSET; IN_INTER; IN_IMAGE; IN_ELIM_THM;
                IN_SING] THEN
    X_GEN_TAC `t:real^1` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `s:real^1`
       (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC))) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[DROP_NEG]) THEN
    REWRITE_TAC[GSYM DROP_EQ; DROP_NEG; DROP_VEC] THEN ASM_REAL_ARITH_TAC]);;

let FOURIER_INTEGRAL_INV_EXP_KERNEL = prove
 (`!r cp cm (c:real->complex) x.
     &0 < r /\ (!t. &0 < t ==> c t = cp /\ c(--t) = cm)
     ==> ((\t. cexp(Cx(&2 * pi) * ii * Cx x * Cx(drop t)) *
               c(drop t) * Cx(exp(--(r * abs(drop t)))))
          has_integral
          (cp * inv(Cx r - ii * Cx(&2 * pi * x)) +
           cm * inv(Cx r + ii * Cx(&2 * pi * x))))
         (:real^1)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_INTEGRAL_TWO_HALF_LINES THEN
  EXISTS_TAC
   `\t. cp * cexp(--((Cx r - ii * Cx(&2 * pi * x)) * Cx(drop t)))` THEN
  EXISTS_TAC
   `\t. cm * cexp(--((Cx r + ii * Cx(&2 * pi * x)) * Cx(drop t)))` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HAS_INTEGRAL_COMPLEX_LMUL THEN
    MATCH_MP_TAC HAS_INTEGRAL_CEXP_HALF_LINE THEN
    ASM_REWRITE_TAC[RE_SUB; RE_CX; RE_MUL_II; IM_CX; REAL_NEG_0;
                    REAL_SUB_RZERO];
    MATCH_MP_TAC HAS_INTEGRAL_COMPLEX_LMUL THEN
    MATCH_MP_TAC HAS_INTEGRAL_CEXP_HALF_LINE THEN
    ASM_REWRITE_TAC[RE_ADD; RE_CX; RE_MUL_II; IM_CX; REAL_NEG_0;
                    REAL_ADD_RID];
    ALL_TAC] THEN
  X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `drop t`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[DROP_NEG] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < t ==> abs t = t /\ abs(--t) = t`] THEN
  REWRITE_TAC[CX_EXP] THEN CONJ_TAC THEN
  MATCH_MP_TAC(COMPLEX_RING
   `cexp a * cexp b = cexp c ==> cexp a * p * cexp b = p * cexp c`) THEN
  REWRITE_TAC[GSYM CEXP_ADD] THEN AP_TERM_TAC THEN
  REWRITE_TAC[CX_MUL; CX_NEG] THEN CONV_TAC COMPLEX_RING);;

let FOURIER_INTEGRAL_INV_T_EXP_KERNEL = prove
 (`!r cp cm (c:real->complex) x.
     &0 < r /\ (!t. &0 < t ==> c t = cp /\ c(--t) = cm)
     ==> ((\t. cexp(Cx(&2 * pi) * ii * Cx x * Cx(drop t)) *
               c(drop t) * Cx(abs(drop t) * exp(--(r * abs(drop t)))))
          has_integral
          (cp * inv((Cx r - ii * Cx(&2 * pi * x)) pow 2) +
           cm * inv((Cx r + ii * Cx(&2 * pi * x)) pow 2)))
         (:real^1)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_INTEGRAL_TWO_HALF_LINES THEN
  EXISTS_TAC
   `\t. cp * Cx(drop t) *
        cexp(--((Cx r - ii * Cx(&2 * pi * x)) * Cx(drop t)))` THEN
  EXISTS_TAC
   `\t. cm * Cx(drop t) *
        cexp(--((Cx r + ii * Cx(&2 * pi * x)) * Cx(drop t)))` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HAS_INTEGRAL_COMPLEX_LMUL THEN
    MATCH_MP_TAC HAS_INTEGRAL_T_CEXP_HALF_LINE THEN
    ASM_REWRITE_TAC[RE_SUB; RE_CX; RE_MUL_II; IM_CX; REAL_NEG_0;
                    REAL_SUB_RZERO];
    MATCH_MP_TAC HAS_INTEGRAL_COMPLEX_LMUL THEN
    MATCH_MP_TAC HAS_INTEGRAL_T_CEXP_HALF_LINE THEN
    ASM_REWRITE_TAC[RE_ADD; RE_CX; RE_MUL_II; IM_CX; REAL_NEG_0;
                    REAL_ADD_RID];
    ALL_TAC] THEN
  X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `drop t`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[DROP_NEG] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < t ==> abs t = t /\ abs(--t) = t`] THEN
  REWRITE_TAC[CX_EXP; CX_MUL] THEN CONJ_TAC THEN
  MATCH_MP_TAC(COMPLEX_RING
   `cexp a * cexp b = cexp c
    ==> cexp a * p * q * cexp b = p * q * cexp c`) THEN
  REWRITE_TAC[GSYM CEXP_ADD] THEN AP_TERM_TAC THEN
  REWRITE_TAC[CX_MUL; CX_NEG] THEN CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* Integrability, boundedness and L^2 facts for the kernels and the          *)
(* Poisson functions.                                                        *)
(* ------------------------------------------------------------------------- *)

let EXP_KERNEL_ABSINT = prove
 (`!r. &0 < r
       ==> (\t. Cx(exp(--(r * abs(drop t))))) absolutely_integrable_on
           (:real^1) /\
           (\t. Cx(abs(drop t) * exp(--(r * abs(drop t)))))
           absolutely_integrable_on (:real^1)`,
  GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THEN
  MATCH_MP_TAC NONNEGATIVE_ABSOLUTELY_INTEGRABLE THEN
  (CONJ_TAC THENL
    [REWRITE_TAC[DIMINDEX_2; IN_UNIV] THEN REPEAT GEN_TAC THEN
     DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC o MATCH_MP
       (ARITH_RULE `1 <= i /\ i <= 2 ==> i = 1 \/ i = 2`)) THEN
     REWRITE_TAC[GSYM RE_DEF; GSYM IM_DEF; RE_CX; IM_CX; REAL_LE_REFL] THEN
     SIMP_TAC[REAL_EXP_POS_LE; REAL_LE_MUL; REAL_ABS_POS];
     MATCH_MP_TAC HAS_INTEGRAL_INTEGRABLE])
  THENL
   [MP_TAC(ISPECL [`r:real`; `Cx(&1)`; `Cx(&1)`; `\t:real. Cx(&1)`; `&0`]
      FOURIER_INTEGRAL_INV_EXP_KERNEL);
    MP_TAC(ISPECL [`r:real`; `Cx(&1)`; `Cx(&1)`; `\t:real. Cx(&1)`; `&0`]
      FOURIER_INTEGRAL_INV_T_EXP_KERNEL)] THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO; CEXP_0;
                  COMPLEX_MUL_LID] THEN
  MESON_TAC[]);;

let L2_BOUNDED_ABSINT = prove
 (`!f:real^1->complex B.
     f absolutely_integrable_on (:real^1) /\ (!x. norm(f x) <= B)
     ==> f IN complex_l2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ABSOLUTELY_INTEGRABLE_MEASURABLE] THEN
  STRIP_TAC THEN REWRITE_TAC[complex_l2; lspace; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_INTEGRABLE THEN
  EXISTS_TAC `\z:real^1. B % lift(norm((f:real^1->complex) z))` THEN
  ASM_SIMP_TAC[INTEGRABLE_CMUL] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MEASURABLE_ON_LIFT_RPOW THEN
    ASM_SIMP_TAC[MEASURABLE_ON_NORM] THEN REAL_ARITH_TAC;
    REWRITE_TAC[IN_UNIV; DROP_CMUL; LIFT_DROP; NORM_LIFT; RPOW_POW] THEN
    REWRITE_TAC[REAL_ABS_POW; REAL_ABS_NORM; REAL_POW_2] THEN
    X_GEN_TAC `x:real^1` THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_REWRITE_TAC[NORM_POS_LE]]);;

let POISSON_DOMINATOR = prove
 (`!e x a c.
     &0 < e /\ &0 <= c /\ a * (e pow 2 + x pow 2) <= c
     ==> a <= (c * (&1 + inv(e pow 2))) * inv(&1 + x pow 2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < e pow 2 /\ &0 <= x pow 2` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_LT; REAL_LE_POW_2]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < e pow 2 + x pow 2 /\ &0 < &1 + x pow 2`
  STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `c * inv(e pow 2 + x pow 2)` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[GSYM real_div; REAL_LE_RDIV_EQ]; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_REWRITE_TAC[GSYM real_div] THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
  MP_TAC(SPECL [`e pow 2`; `e pow 2 + x pow 2`] REAL_LE_INV2) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `x pow 2 * inv(e pow 2 + x pow 2) <= &1` MP_TAC THENL
   [ASM_SIMP_TAC[GSYM real_div; REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

let POISSON_DOMINATOR2 = prove
 (`!e x a.
     &0 < e /\ a * (e pow 2 + x pow 2) pow 2 <= &1
     ==> a * (e pow 2 + x pow 2) <= inv(e pow 2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < e pow 2 /\ &0 <= x pow 2` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_LT; REAL_LE_POW_2]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < e pow 2 + x pow 2` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `inv(e pow 2 + x pow 2)` THEN
  CONJ_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    ASM_SIMP_TAC[GSYM real_div; REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC]);;

let POISSON_FRAC_BOUND1 = prove
 (`!d p. &0 < d /\ p pow 2 <= d ==> (p / d) pow 2 * d <= &1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(p / d) pow 2 * d = p pow 2 / d` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < d` THEN CONV_TAC REAL_FIELD;
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_MUL_LID]]);;

let POISSON_FRAC_BOUND2 = prove
 (`!d p. &0 < d /\ p pow 2 <= d pow 2
         ==> (p / d pow 2) pow 2 * d pow 2 <= &1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(p / d pow 2) pow 2 * d pow 2 = p pow 2 / d pow 2`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < d` THEN CONV_TAC REAL_FIELD;
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_MUL_LID; REAL_POW_LT]]);;

(* ------------------------------------------------------------------------- *)
(* PDE.Analysis.isHilbertPair_poisson: for e > 0, the Hilbert transform      *)
(* of e/(e^2 + x^2) is x/(e^2 + x^2).                                        *)
(* ------------------------------------------------------------------------- *)

let POISSON_KERNEL_ALGEBRA = prove
 (`!e x. &0 < e
         ==> Cx pi * inv(Cx(&2 * pi * e) - ii * Cx(&2 * pi * x)) +
             Cx pi * inv(Cx(&2 * pi * e) + ii * Cx(&2 * pi * x)) =
             Cx(e / (e pow 2 + x pow 2)) /\
             --ii * Cx pi * inv(Cx(&2 * pi * e) - ii * Cx(&2 * pi * x)) +
             ii * Cx pi * inv(Cx(&2 * pi * e) + ii * Cx(&2 * pi * x)) =
             Cx(x / (e pow 2 + x pow 2))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < pi * e` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MUL; PI_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < e pow 2 + x pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LTE_ADD THEN ASM_SIMP_TAC[REAL_POW_LT; REAL_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(Cx(&2 * pi * e) - ii * Cx(&2 * pi * x) = Cx(&0)) /\
    ~(Cx(&2 * pi * e) + ii * Cx(&2 * pi * x) = Cx(&0))`
  MP_TAC THENL
   [CONJ_TAC THEN DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN
    REWRITE_TAC[RE_SUB; RE_ADD; RE_CX; RE_MUL_II; IM_CX] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(Cx(e pow 2 + x pow 2) = Cx(&0))` MP_TAC THENL
   [REWRITE_TAC[CX_INJ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC PI_NZ THEN REWRITE_TAC[GSYM CX_INJ] THEN
  MP_TAC COMPLEX_POW_II_2 THEN
  REWRITE_TAC[CX_DIV; CX_ADD; CX_MUL; CX_POW] THEN
  CONV_TAC COMPLEX_FIELD);;

let POISSON_MEASURABLE_TAC =
  MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON THEN
  REWRITE_TAC[CX_DIV; CX_ADD; CX_SUB; CX_MUL; CX_NEG; CX_POW] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_DIV THEN
  SIMP_TAC[CONTINUOUS_ON_ADD; CONTINUOUS_ON_SUB; CONTINUOUS_ON_NEG;
           CONTINUOUS_ON_COMPLEX_MUL; CONTINUOUS_ON_COMPLEX_POW;
           CONTINUOUS_ON_CONST; CONTINUOUS_ON_CX_DROP; CONTINUOUS_ON_ID] THEN
  REWRITE_TAC[IN_UNIV; GSYM CX_POW; GSYM CX_ADD; CX_INJ] THEN
  GEN_TAC THEN MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(x = &0)`) THEN
  ASM_SIMP_TAC[REAL_POW_LT; REAL_LTE_ADD; REAL_LE_POW_2];;

let IS_HILBERT_PAIR_POISSON = prove
 (`!e. &0 < e
       ==> is_hilbert_pair (\x. e / (e pow 2 + x pow 2))
                           (\x. x / (e pow 2 + x pow 2))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC IS_HILBERT_PAIR_DIRECT THEN
  EXISTS_TAC `\xi. Cx pi * Cx(exp(--((&2 * pi * e) * abs xi)))` THEN
  SUBGOAL_THEN `&0 < &2 * pi * e` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_OF_NUM_LT; ARITH] THEN
    ASM_SIMP_TAC[REAL_LT_MUL; PI_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\z. Cx pi * Cx(exp(--((&2 * pi * e) * abs(drop z)))))
    absolutely_integrable_on (:real^1)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_COMPLEX_LMUL THEN
    ASM_SIMP_TAC[EXP_KERNEL_ABSINT];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC L2_BOUNDED_ABSINT THEN EXISTS_TAC `pi` THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_EXP] THEN
    X_GEN_TAC `z:real^1` THEN
    MP_TAC PI_POS THEN SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`] THEN
    DISCH_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    REWRITE_TAC[GSYM REAL_EXP_0; REAL_EXP_MONO_LE; REAL_NEG_LE0] THEN
    ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE; REAL_ABS_POS];
    MATCH_MP_TAC L2_DOMINATED THEN EXISTS_TAC `&1 * (&1 + inv(e pow 2))` THEN
    CONJ_TAC THENL [POISSON_MEASURABLE_TAC; ALL_TAC] THEN
    X_GEN_TAC `x:real^1` THEN MATCH_MP_TAC POISSON_DOMINATOR THEN
    ASM_REWRITE_TAC[REAL_POS; COMPLEX_NORM_CX; REAL_POW2_ABS] THEN
    MATCH_MP_TAC POISSON_FRAC_BOUND1 THEN
    MP_TAC(SPEC `drop x` REAL_LE_POW_2) THEN
    MP_TAC(SPECL [`e:real`; `2`] REAL_POW_LT) THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC;
    MATCH_MP_TAC L2_DOMINATED THEN EXISTS_TAC `&1 * (&1 + inv(e pow 2))` THEN
    CONJ_TAC THENL [POISSON_MEASURABLE_TAC; ALL_TAC] THEN
    X_GEN_TAC `x:real^1` THEN MATCH_MP_TAC POISSON_DOMINATOR THEN
    ASM_REWRITE_TAC[REAL_POS; COMPLEX_NORM_CX; REAL_POW2_ABS] THEN
    MATCH_MP_TAC POISSON_FRAC_BOUND1 THEN
    MP_TAC(SPEC `drop x` REAL_LE_POW_2) THEN
    MP_TAC(SPECL [`e:real`; `2`] REAL_POW_LT) THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC;
    X_GEN_TAC `x:real` THEN REWRITE_TAC[fourier_integral_inv] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC INTEGRAL_UNIQUE THEN
    MP_TAC(ISPECL [`&2 * pi * e`; `Cx pi`; `Cx pi`; `\t:real. Cx pi`;
                   `x:real`] FOURIER_INTEGRAL_INV_EXP_KERNEL) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[POISSON_KERNEL_ALGEBRA];
    X_GEN_TAC `x:real` THEN REWRITE_TAC[fourier_integral_inv] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC INTEGRAL_UNIQUE THEN
    MP_TAC(ISPECL [`&2 * pi * e`; `--ii * Cx pi`; `ii * Cx pi`;
                   `\t:real. hilbert_symbol t * Cx pi`; `x:real`]
      FOURIER_INTEGRAL_INV_EXP_KERNEL) THEN
    ASM_REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[hilbert_symbol] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 < t ==> ~(t < &0) /\ --t < &0`];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[POISSON_KERNEL_ALGEBRA]]);;

(* ------------------------------------------------------------------------- *)
(* PDE.Analysis.isHilbertPair_deriv_poisson: the x-derivatives,              *)
(* -2 e x/(e^2 + x^2)^2 and (e^2 - x^2)/(e^2 + x^2)^2.                       *)
(* ------------------------------------------------------------------------- *)

let T_EXP_BOUND = prove
 (`!r t. &0 < r ==> abs(abs t * exp(--(r * abs t))) <= inv r`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_ABS; REAL_ABS_EXP; REAL_EXP_NEG] THEN
  REWRITE_TAC[GSYM real_div] THEN
  SIMP_TAC[REAL_LE_LDIV_EQ; REAL_EXP_POS_LT] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `inv r * (r * abs t)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_MUL_ASSOC; REAL_MUL_LINV; REAL_LT_IMP_NZ;
                 REAL_MUL_LID; REAL_LE_REFL];
    MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN
    MP_TAC(SPEC `r * abs t` REAL_EXP_LE_X) THEN REAL_ARITH_TAC]);;

let DERIV_POISSON_KERNEL_ALGEBRA = prove
 (`!e x.
     &0 < e
     ==> --Cx(&2 * pi pow 2) * --ii *
         inv((Cx(&2 * pi * e) - ii * Cx(&2 * pi * x)) pow 2) +
         --Cx(&2 * pi pow 2) * ii *
         inv((Cx(&2 * pi * e) + ii * Cx(&2 * pi * x)) pow 2) =
         Cx(--(&2 * e * x) / (e pow 2 + x pow 2) pow 2) /\
         --ii * --Cx(&2 * pi pow 2) * --ii *
         inv((Cx(&2 * pi * e) - ii * Cx(&2 * pi * x)) pow 2) +
         ii * --Cx(&2 * pi pow 2) * ii *
         inv((Cx(&2 * pi * e) + ii * Cx(&2 * pi * x)) pow 2) =
         Cx((e pow 2 - x pow 2) / (e pow 2 + x pow 2) pow 2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < pi * e` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MUL; PI_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < e pow 2 + x pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LTE_ADD THEN ASM_SIMP_TAC[REAL_POW_LT; REAL_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(Cx(&2 * pi * e) - ii * Cx(&2 * pi * x) = Cx(&0)) /\
    ~(Cx(&2 * pi * e) + ii * Cx(&2 * pi * x) = Cx(&0))`
  MP_TAC THENL
   [CONJ_TAC THEN DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN
    REWRITE_TAC[RE_SUB; RE_ADD; RE_CX; RE_MUL_II; IM_CX] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(Cx(e pow 2 + x pow 2) = Cx(&0))` MP_TAC THENL
   [REWRITE_TAC[CX_INJ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC PI_NZ THEN REWRITE_TAC[GSYM CX_INJ] THEN
  MP_TAC COMPLEX_POW_II_2 THEN
  REWRITE_TAC[CX_DIV; CX_ADD; CX_SUB; CX_NEG; CX_MUL; CX_POW] THEN
  CONV_TAC COMPLEX_FIELD);;

let rec POISSON_CONTINUOUS_TAC g =
  FIRST
   [MATCH_ACCEPT_TAC CONTINUOUS_ON_CONST;
    MATCH_MP_TAC CONTINUOUS_ON_CX_DROP THEN MATCH_ACCEPT_TAC CONTINUOUS_ON_ID;
    MATCH_MP_TAC CONTINUOUS_ON_NEG THEN POISSON_CONTINUOUS_TAC;
    MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_POW THEN POISSON_CONTINUOUS_TAC;
    MATCH_MP_TAC CONTINUOUS_ON_ADD THEN CONJ_TAC THEN POISSON_CONTINUOUS_TAC;
    MATCH_MP_TAC CONTINUOUS_ON_SUB THEN CONJ_TAC THEN POISSON_CONTINUOUS_TAC;
    MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN CONJ_TAC THEN
    POISSON_CONTINUOUS_TAC] g;;

let POISSON_DERIV_MEASURABLE_TAC =
  MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON THEN
  REWRITE_TAC[CX_DIV; CX_ADD; CX_SUB; CX_MUL; CX_NEG; CX_POW] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_DIV THEN
  REPEAT CONJ_TAC THENL [POISSON_CONTINUOUS_TAC; POISSON_CONTINUOUS_TAC;
                         ALL_TAC] THEN
  REWRITE_TAC[IN_UNIV; GSYM CX_POW; GSYM CX_ADD; CX_INJ] THEN
  GEN_TAC THEN MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(x = &0)`) THEN
  MATCH_MP_TAC REAL_POW_LT THEN
  ASM_SIMP_TAC[REAL_POW_LT; REAL_LTE_ADD; REAL_LE_POW_2];;

let IS_HILBERT_PAIR_DERIV_POISSON = prove
 (`!e. &0 < e
       ==> is_hilbert_pair
             (\x. --(&2 * e * x) / (e pow 2 + x pow 2) pow 2)
             (\x. (e pow 2 - x pow 2) / (e pow 2 + x pow 2) pow 2)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC IS_HILBERT_PAIR_DIRECT THEN
  EXISTS_TAC
   `\xi. --Cx(&2 * pi pow 2) * hilbert_symbol xi *
         Cx(abs xi * exp(--((&2 * pi * e) * abs xi)))` THEN
  SUBGOAL_THEN `&0 < &2 * pi * e` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_OF_NUM_LT; ARITH] THEN
    ASM_SIMP_TAC[REAL_LT_MUL; PI_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &2 * pi pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
    MATCH_MP_TAC REAL_POW_LE THEN MP_TAC PI_POS THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. &0 < e pow 2 + x pow 2` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC REAL_LTE_ADD THEN
    ASM_SIMP_TAC[REAL_POW_LT; REAL_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\z. --Cx(&2 * pi pow 2) * hilbert_symbol(drop z) *
         Cx(abs(drop z) * exp(--((&2 * pi * e) * abs(drop z)))))
    absolutely_integrable_on (:real^1)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_COMPLEX_LMUL THEN
    MP_TAC(ISPEC `\t. Cx(abs t * exp(--((&2 * pi * e) * abs t)))`
      HILBERT_SYMBOL_MUL_ABSINT) THEN
    ASM_SIMP_TAC[EXP_KERNEL_ABSINT];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC L2_BOUNDED_ABSINT THEN
    EXISTS_TAC `(&2 * pi pow 2) * inv(&2 * pi * e)` THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_MUL; NORM_NEG; COMPLEX_NORM_CX] THEN
    X_GEN_TAC `z:real^1` THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_SIMP_TAC[NORM_HILBERT_SYMBOL_LE_1; NORM_POS_LE; REAL_ABS_POS;
                 T_EXP_BOUND];
    MATCH_MP_TAC L2_DOMINATED THEN
    EXISTS_TAC `inv(e pow 2) * (&1 + inv(e pow 2))` THEN
    CONJ_TAC THENL [POISSON_DERIV_MEASURABLE_TAC; ALL_TAC] THEN
    X_GEN_TAC `x:real^1` THEN MATCH_MP_TAC POISSON_DOMINATOR THEN
    ASM_REWRITE_TAC[REAL_LE_INV_EQ; REAL_LE_POW_2; COMPLEX_NORM_CX;
                    REAL_POW2_ABS] THEN
    MATCH_MP_TAC POISSON_DOMINATOR2 THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC POISSON_FRAC_BOUND2 THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `e pow 2 - drop x pow 2` REAL_LE_POW_2) THEN
    REAL_ARITH_TAC;
    MATCH_MP_TAC L2_DOMINATED THEN
    EXISTS_TAC `inv(e pow 2) * (&1 + inv(e pow 2))` THEN
    CONJ_TAC THENL [POISSON_DERIV_MEASURABLE_TAC; ALL_TAC] THEN
    X_GEN_TAC `x:real^1` THEN MATCH_MP_TAC POISSON_DOMINATOR THEN
    ASM_REWRITE_TAC[REAL_LE_INV_EQ; REAL_LE_POW_2; COMPLEX_NORM_CX;
                    REAL_POW2_ABS] THEN
    MATCH_MP_TAC POISSON_DOMINATOR2 THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC POISSON_FRAC_BOUND2 THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `e * drop x` REAL_LE_POW_2) THEN
    REAL_ARITH_TAC;
    X_GEN_TAC `x:real` THEN REWRITE_TAC[fourier_integral_inv] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC INTEGRAL_UNIQUE THEN
    MP_TAC(ISPECL [`&2 * pi * e`; `--Cx(&2 * pi pow 2) * --ii`;
                   `--Cx(&2 * pi pow 2) * ii`;
                   `\t:real. --Cx(&2 * pi pow 2) * hilbert_symbol t`;
                   `x:real`]
      FOURIER_INTEGRAL_INV_T_EXP_KERNEL) THEN
    ASM_REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[hilbert_symbol] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 < t ==> ~(t < &0) /\ --t < &0`];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[DERIV_POISSON_KERNEL_ALGEBRA];
    X_GEN_TAC `x:real` THEN REWRITE_TAC[fourier_integral_inv] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC INTEGRAL_UNIQUE THEN
    MP_TAC(ISPECL [`&2 * pi * e`; `--ii * --Cx(&2 * pi pow 2) * --ii`;
                   `ii * --Cx(&2 * pi pow 2) * ii`;
                   `\t:real. hilbert_symbol t * --Cx(&2 * pi pow 2) *
                             hilbert_symbol t`;
                   `x:real`]
      FOURIER_INTEGRAL_INV_T_EXP_KERNEL) THEN
    ASM_REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[hilbert_symbol] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 < t ==> ~(t < &0) /\ --t < &0`];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_SIMP_TAC[DERIV_POISSON_KERNEL_ALGEBRA]]);;

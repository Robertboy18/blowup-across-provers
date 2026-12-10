(* ========================================================================= *)
(* Operations on complex L^2(R): existence of the L^2 Fourier transform and  *)
(* its inverse, the two L^2 inversion formulas, scalar multiples, the        *)
(* Hilbert symbol, H H f = -f, and the Hilbert-pair facts const_mul, rotate, *)
(* translate and memLp_right.                                                *)
(* ========================================================================= *)

needs "Autoformalization/fourier_transform.ml";;

prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The Hilbert symbol.                                                       *)
(* ------------------------------------------------------------------------- *)

let HILBERT_SYMBOL_OF_POS = prove
 (`!xi. &0 < xi ==> hilbert_symbol xi = --ii`,
  SIMP_TAC[hilbert_symbol; REAL_ARITH `&0 < xi ==> ~(xi < &0)`]);;

let HILBERT_SYMBOL_OF_NEG = prove
 (`!xi. xi < &0 ==> hilbert_symbol xi = ii`,
  SIMP_TAC[hilbert_symbol]);;

let HILBERT_SYMBOL_ZERO = prove
 (`hilbert_symbol(&0) = Cx(&0)`,
  REWRITE_TAC[hilbert_symbol; REAL_LT_REFL]);;

let HILBERT_SYMBOL_SQ_OF_NE_ZERO = prove
 (`!xi. ~(xi = &0) ==> hilbert_symbol xi * hilbert_symbol xi = --Cx(&1)`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[hilbert_symbol] THEN
  REPEAT COND_CASES_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_LNEG; COMPLEX_MUL_RNEG; COMPLEX_NEG_NEG] THEN
  REWRITE_TAC[GSYM COMPLEX_POW_2; COMPLEX_POW_II_2] THEN
  ASM_MESON_TAC[REAL_ARITH `~(x < &0) /\ ~(&0 < x) ==> x = &0`]);;

let NORM_HILBERT_SYMBOL_OF_NE_ZERO = prove
 (`!xi. ~(xi = &0) ==> norm(hilbert_symbol xi) = &1`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[hilbert_symbol] THEN
  REPEAT COND_CASES_TAC THEN
  REWRITE_TAC[NORM_NEG; COMPLEX_NORM_II] THEN ASM_REAL_ARITH_TAC);;

let HILBERT_TRANSFORM_APPLY = prove
 (`!f. hilbert_transform f =
       l2_fourier_inv (hilbert_multiplier (l2_fourier f))`,
  REWRITE_TAC[hilbert_transform]);;

let COE_HILBERT_MULTIPLIER = prove
 (`!g xi. hilbert_multiplier g xi = hilbert_symbol(drop xi) * g xi`,
  REWRITE_TAC[hilbert_multiplier]);;

(* ------------------------------------------------------------------------- *)
(* Closure properties of complex L^2(R).                                     *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_L2_CMUL = prove
 (`!f:real^1->complex c. f IN complex_l2 ==> (\x. c * f x) IN complex_l2`,
  REWRITE_TAC[complex_l2] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC LSPACE_COMPLEX_LMUL THEN ASM_REWRITE_TAC[]);;

let COMPLEX_L2_SCHWARTZ_INTEGRABLE = prove
 (`!f:real^1->complex h.
     f IN complex_l2 /\ schwartz h
     ==> (\x. f x * h(drop x)) integrable_on (:real^1)`,
  REWRITE_TAC[complex_l2] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC L2_SCHWARTZ_PRODUCT_INTEGRABLE THEN ASM_REWRITE_TAC[]);;

let COMPLEX_L2_BOUNDED_MUL = prove
 (`!(m:real^1->complex) f.
     m measurable_on (:real^1) /\ (!x. norm(m x) <= &1) /\ f IN complex_l2
     ==> (\x. m x * f x) IN complex_l2`,
  REWRITE_TAC[complex_l2; lspace; IN_ELIM_THM] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC MEASURABLE_ON_COMPLEX_MUL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_INTEGRABLE THEN
    EXISTS_TAC `\x:real^1. lift(norm((f:real^1->complex) x) rpow &2)` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MEASURABLE_ON_LIFT_RPOW THEN
      CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
      MATCH_MP_TAC MEASURABLE_ON_NORM THEN
      MATCH_MP_TAC MEASURABLE_ON_COMPLEX_MUL THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_UNIV; LIFT_DROP; NORM_LIFT; RPOW_POW] THEN
      REWRITE_TAC[REAL_ABS_POW; REAL_ABS_MUL; REAL_ABS_NORM;
                  COMPLEX_NORM_MUL] THEN
      X_GEN_TAC `x:real^1` THEN MATCH_MP_TAC REAL_POW_LE2 THEN
      SIMP_TAC[REAL_LE_MUL; NORM_POS_LE] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[NORM_POS_LE]]]);;

(* PDE.Analysis.hilbertMultiplier_memLp. *)
let HILBERT_MULTIPLIER_L2 = prove
 (`!g. g IN complex_l2
       ==> (\xi. hilbert_symbol(drop xi) * g xi) IN complex_l2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\x:real^1. hilbert_symbol(drop x)`; `g:real^1->complex`]
    COMPLEX_L2_BOUNDED_MUL) THEN
  ASM_REWRITE_TAC[MEASURABLE_HILBERT_SYMBOL; NORM_HILBERT_SYMBOL_LE_1]);;

let HILBERT_MULTIPLIER_IN_L2 = prove
 (`!g. g IN complex_l2 ==> hilbert_multiplier g IN complex_l2`,
  REWRITE_TAC[hilbert_multiplier; HILBERT_MULTIPLIER_L2]);;

(* Affine changes of variable x |-> c x + b with c <> 0. *)
let LSPACE_AFFINE_UNIV = prove
 (`!(f:real^1->real^N) p c b.
     ~(c = &0) /\ f IN lspace (:real^1) p
     ==> (\x. f(c % x + b)) IN lspace (:real^1) p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[lspace; IN_ELIM_THM] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `(\x:real^1. (f:real^1->real^N)(c % x + b)) =
      (\y. f(b + y)) o (\x. c % x)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN GEN_TAC THEN AP_TERM_TAC THEN
      VECTOR_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\x:real^1. c % x`; `\y:real^1. (f:real^1->real^N)(b + y)`;
                   `(:real^1)`] MEASURABLE_ON_LINEAR_IMAGE_EQ) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[VECTOR_MUL_LCANCEL] THEN
      MATCH_MP_TAC LINEAR_COMPOSE_CMUL THEN REWRITE_TAC[LINEAR_ID];
      DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN `IMAGE (\x:real^1. c % x) (:real^1) = (:real^1)`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN
      X_GEN_TAC `y:real^1` THEN EXISTS_TAC `inv c % y:real^1` THEN
      ASM_SIMP_TAC[VECTOR_MUL_ASSOC; REAL_MUL_RINV; VECTOR_MUL_LID];
      ALL_TAC] THEN
    MATCH_MP_TAC MEASURABLE_ON_TRANSLATION THEN
    ASM_REWRITE_TAC[TRANSLATION_UNIV];
    MP_TAC(ISPECL [`\x:real^1. lift(norm((f:real^1->real^N) x) rpow p)`;
                   `c:real`; `b:real^1`] INTEGRABLE_DILATE_UNIV) THEN
    ASM_REWRITE_TAC[]]);;

let COMPLEX_L2_TRANSLATE = prove
 (`!f:real^1->complex a. f IN complex_l2 ==> (\x. f(x - a)) IN complex_l2`,
  REWRITE_TAC[complex_l2] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real^1->complex`; `&2`; `&1`; `--a:real^1`]
    LSPACE_AFFINE_UNIV) THEN
  ASM_REWRITE_TAC[VECTOR_MUL_LID; GSYM VECTOR_SUB; REAL_OF_NUM_EQ; ARITH_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Existence of l2_fourier f and l2_fourier_inv g for f, g in L^2: from      *)
(* FOURIER_L2_REP (284O(a), symmetric normalization) after the dilation      *)
(* x |-> c x.                                                                *)
(* ------------------------------------------------------------------------- *)

let COMPLEX_L2_SCALED_SCHWARTZ_INTEGRABLE = prove
 (`!(f:real^1->complex) h c.
     f IN complex_l2 /\ schwartz h /\ ~(c = &0)
     ==> (\x. f x * fourier h (c * drop x)) integrable_on (:real^1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real^1->complex`; `\x. fourier h (&0 + c * x)`]
    COMPLEX_L2_SCHWARTZ_INTEGRABLE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SCHWARTZ_AFFINE THEN
    ASM_SIMP_TAC[SCHWARTZ_FOURIER];
    REWRITE_TAC[REAL_ADD_LID]]);;

let L2_FOURIER_GEN_EXISTS = prove
 (`!(f:real^1->complex) c a (T:(real->complex)->real->complex).
     f IN complex_l2 /\ ~(c = &0) /\ (!h x. T h x = a * fourier h (c * x))
     ==> ?g. g IN complex_l2 /\
             !h. schwartz h
                 ==> integral (:real^1) (\x. g x * h(drop x)) =
                     integral (:real^1) (\x. f x * T h (drop x))`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(\y:real^1. (f:real^1->complex)(inv c % y)) IN complex_l2`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:real^1->complex`; `&2`; `inv c`; `vec 0:real^1`]
      LSPACE_AFFINE_UNIV) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[complex_l2]) THEN
    ASM_REWRITE_TAC[complex_l2; REAL_INV_EQ_0; VECTOR_ADD_RID];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FOURIER_L2_REP o REWRITE_RULE[complex_l2]) THEN
  REWRITE_TAC[GSYM complex_l2] THEN
  DISCH_THEN(X_CHOOSE_THEN `g1:real^1->complex` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\x. (a * Cx(inv(abs c))) * (g1:real^1->complex) x` THEN
  CONJ_TAC THENL [MATCH_MP_TAC COMPLEX_L2_CMUL THEN ASM_REWRITE_TAC[];
                  ALL_TAC] THEN
  X_GEN_TAC `h:real->complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(\x. (g1:real^1->complex) x * h(drop x)) integrable_on (:real^1) /\
    (\x. (f:real^1->complex) x * fourier h (c * drop x))
    integrable_on (:real^1) /\
    (\x. (f:real^1->complex)(inv c % x) * fourier h (drop x))
    integrable_on (:real^1)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC COMPLEX_L2_SCHWARTZ_INTEGRABLE THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC COMPLEX_L2_SCALED_SCHWARTZ_INTEGRABLE THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`\y:real^1. (f:real^1->complex)(inv c % y)`;
                     `fourier h`] COMPLEX_L2_SCHWARTZ_INTEGRABLE) THEN
      ASM_SIMP_TAC[SCHWARTZ_FOURIER]];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
  SUBGOAL_THEN
   `!x. (f:real^1->complex) x * a * fourier h (c * drop x) =
        a * f x * fourier h (c * drop x)`
   (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_COMPLEX_LMUL; INTEGRABLE_COMPLEX_LMUL] THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL [`\z:real^1. (f:real^1->complex)(inv c % z) *
                             fourier h (drop z)`;
                 `c:real`; `vec 0:real^1`] INTEGRAL_DILATE_UNIV) THEN
  ASM_REWRITE_TAC[VECTOR_ADD_RID; VECTOR_MUL_ASSOC; DROP_CMUL] THEN
  ASM_SIMP_TAC[REAL_MUL_LINV; VECTOR_MUL_LID; COMPLEX_CMUL] THEN
  DISCH_THEN(ACCEPT_TAC o SYM));;

let L2_FOURIER_EXISTS = prove
 (`!f. f IN complex_l2
       ==> ?g. g IN complex_l2 /\
               !h. schwartz h
                   ==> integral (:real^1) (\x. g x * h(drop x)) =
                       integral (:real^1)
                         (\x. f x * fourier_integral h (drop x))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC L2_FOURIER_GEN_EXISTS THEN
  MAP_EVERY EXISTS_TAC [`&2 * pi`; `Cx(sqrt(&2 * pi))`] THEN
  ASM_REWRITE_TAC[FOURIER_INTEGRAL_ALT; REAL_MUL_ASSOC; REAL_ENTIRE; PI_NZ;
                  REAL_OF_NUM_EQ; ARITH_EQ]);;

let L2_FOURIER_INV_EXISTS = prove
 (`!g. g IN complex_l2
       ==> ?f. f IN complex_l2 /\
               !h. schwartz h
                   ==> integral (:real^1) (\x. f x * h(drop x)) =
                       integral (:real^1)
                         (\x. g x * fourier_integral_inv h (drop x))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC L2_FOURIER_GEN_EXISTS THEN
  MAP_EVERY EXISTS_TAC [`--(&2 * pi)`; `Cx(sqrt(&2 * pi))`] THEN
  ASM_REWRITE_TAC[FOURIER_INTEGRAL_INV_ALT; REAL_MUL_ASSOC; REAL_MUL_LNEG;
                  REAL_NEG_EQ_0; REAL_ENTIRE; PI_NZ; REAL_OF_NUM_EQ;
                  ARITH_EQ]);;

let L2_FOURIER = prove
 (`!f. f IN complex_l2
       ==> l2_fourier f IN complex_l2 /\
           !h. schwartz h
               ==> integral (:real^1) (\x. l2_fourier f x * h(drop x)) =
                   integral (:real^1)
                     (\x. f x * fourier_integral h (drop x))`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[l2_fourier] THEN
  CONV_TAC SELECT_CONV THEN MATCH_MP_TAC L2_FOURIER_EXISTS THEN
  ASM_REWRITE_TAC[]);;

let L2_FOURIER_INV = prove
 (`!g. g IN complex_l2
       ==> l2_fourier_inv g IN complex_l2 /\
           !h. schwartz h
               ==> integral (:real^1) (\x. l2_fourier_inv g x * h(drop x)) =
                   integral (:real^1)
                     (\x. g x * fourier_integral_inv h (drop x))`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[l2_fourier_inv] THEN
  CONV_TAC SELECT_CONV THEN MATCH_MP_TAC L2_FOURIER_INV_EXISTS THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Inversion on L^2 and scalar multiples.                                    *)
(* ------------------------------------------------------------------------- *)

let L2_FOURIER_INV_L2_FOURIER = prove
 (`!f. f IN complex_l2
       ==> negligible {x | ~(l2_fourier_inv (l2_fourier f) x = f x)}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l2_fourier f`; `f:real^1->complex`]
    L2_FOURIER_INV_UNIQUE) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `h:real->complex` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `fourier_integral_inv h` o CONJUNCT2 o
              MATCH_MP L2_FOURIER) THEN
  ASM_SIMP_TAC[SCHWARTZ_FOURIER_INTEGRAL_INV;
               FOURIER_INTEGRAL_INVERSION_ALT]);;

let L2_FOURIER_L2_FOURIER_INV = prove
 (`!g. g IN complex_l2
       ==> negligible {x | ~(l2_fourier (l2_fourier_inv g) x = g x)}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l2_fourier_inv g`; `g:real^1->complex`]
    L2_FOURIER_UNIQUE) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `h:real->complex` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `fourier_integral h` o CONJUNCT2 o
              MATCH_MP L2_FOURIER_INV) THEN
  ASM_SIMP_TAC[SCHWARTZ_FOURIER_INTEGRAL; FOURIER_INTEGRAL_INVERSION]);;

let L2_FOURIER_CMUL = prove
 (`!f c. f IN complex_l2
         ==> negligible {x | ~(l2_fourier (\x. c * f x) x =
                               c * l2_fourier f x)}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP L2_FOURIER) THEN
  MP_TAC(ISPECL [`\x. c * (f:real^1->complex) x`;
                 `\x. c * l2_fourier f x`] L2_FOURIER_UNIQUE) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC COMPLEX_L2_CMUL THEN ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
  X_GEN_TAC `h:real->complex` THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
  SUBGOAL_THEN
   `(\x. l2_fourier f x * h(drop x)) integrable_on (:real^1) /\
    (\x. (f:real^1->complex) x * fourier_integral h (drop x))
    integrable_on (:real^1)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC COMPLEX_L2_SCHWARTZ_INTEGRABLE THEN
    ASM_SIMP_TAC[ETA_AX; SCHWARTZ_FOURIER_INTEGRAL];
    ASM_SIMP_TAC[INTEGRAL_COMPLEX_LMUL]]);;

let L2_FOURIER_INV_CMUL = prove
 (`!g c. g IN complex_l2
         ==> negligible {x | ~(l2_fourier_inv (\x. c * g x) x =
                               c * l2_fourier_inv g x)}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP L2_FOURIER_INV) THEN
  MP_TAC(ISPECL [`\x. c * (g:real^1->complex) x`;
                 `\x. c * l2_fourier_inv g x`] L2_FOURIER_INV_UNIQUE) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC COMPLEX_L2_CMUL THEN ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
  X_GEN_TAC `h:real->complex` THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC] THEN
  SUBGOAL_THEN
   `(\x. l2_fourier_inv g x * h(drop x)) integrable_on (:real^1) /\
    (\x. (g:real^1->complex) x * fourier_integral_inv h (drop x))
    integrable_on (:real^1)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC COMPLEX_L2_SCHWARTZ_INTEGRABLE THEN
    ASM_SIMP_TAC[ETA_AX; SCHWARTZ_FOURIER_INTEGRAL_INV];
    ASM_SIMP_TAC[INTEGRAL_COMPLEX_LMUL]]);;

(* ------------------------------------------------------------------------- *)
(* The Hilbert transform: L^2 bounds, its Fourier transform, H H = -id and   *)
(* scalar multiples.                                                         *)
(* ------------------------------------------------------------------------- *)

let L2_FOURIER_IN_L2 = prove
 (`!f. f IN complex_l2 ==> l2_fourier f IN complex_l2`,
  SIMP_TAC[L2_FOURIER]);;

let L2_FOURIER_INV_IN_L2 = prove
 (`!g. g IN complex_l2 ==> l2_fourier_inv g IN complex_l2`,
  SIMP_TAC[L2_FOURIER_INV]);;

(* PDE.Analysis.hilbertMultiplier_sq. *)
let HILBERT_MULTIPLIER_SQ = prove
 (`!g:real^1->complex.
     negligible
      {x | ~(hilbert_multiplier (hilbert_multiplier g) x = --(g x))}`,
  GEN_TAC THEN MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN
  EXISTS_TAC `{vec 0:real^1}` THEN REWRITE_TAC[NEGLIGIBLE_SING] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_SING] THEN
  X_GEN_TAC `x:real^1` THEN ASM_CASES_TAC `x:real^1 = vec 0` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(drop x = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[DROP_EQ_0]; ALL_TAC] THEN
  ASM_SIMP_TAC[hilbert_multiplier; COMPLEX_MUL_ASSOC;
               HILBERT_SYMBOL_SQ_OF_NE_ZERO] THEN
  CONV_TAC COMPLEX_RING);;

let HILBERT_TRANSFORM_L2 = prove
 (`!f. f IN complex_l2 ==> hilbert_transform f IN complex_l2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[hilbert_transform] THEN
  MATCH_MP_TAC L2_FOURIER_INV_IN_L2 THEN
  MATCH_MP_TAC HILBERT_MULTIPLIER_IN_L2 THEN ASM_SIMP_TAC[L2_FOURIER_IN_L2]);;

(* PDE.Analysis.fourier_hilbertTransform. *)
let L2_FOURIER_HILBERT_TRANSFORM = prove
 (`!f. f IN complex_l2
       ==> negligible {x | ~(l2_fourier (hilbert_transform f) x =
                             hilbert_multiplier (l2_fourier f) x)}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[hilbert_transform] THEN
  MATCH_MP_TAC L2_FOURIER_L2_FOURIER_INV THEN
  MATCH_MP_TAC HILBERT_MULTIPLIER_IN_L2 THEN ASM_SIMP_TAC[L2_FOURIER_IN_L2]);;

(* PDE.Analysis.hilbertTransform_sq. *)
let HILBERT_TRANSFORM_SQ = prove
 (`!f. f IN complex_l2
       ==> negligible {x | ~(hilbert_transform (hilbert_transform f) x =
                             --(f x))}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `hilbert_transform (hilbert_transform f) =
    l2_fourier_inv (\x. --Cx(&1) * l2_fourier f x)`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [hilbert_transform] THEN
    MATCH_MP_TAC L2_FOURIER_INV_CONG THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN
    EXISTS_TAC
     `{x | ~(l2_fourier (hilbert_transform f) x =
             hilbert_multiplier (l2_fourier f) x)} UNION
      {x | ~(hilbert_multiplier (hilbert_multiplier (l2_fourier f)) x =
             --(l2_fourier f x))}` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[NEGLIGIBLE_UNION_EQ] THEN CONJ_TAC THENL
       [MATCH_MP_TAC L2_FOURIER_HILBERT_TRANSFORM THEN ASM_REWRITE_TAC[];
        ACCEPT_TAC(ISPEC `l2_fourier f` HILBERT_MULTIPLIER_SQ)];
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNION; hilbert_multiplier] THEN
      X_GEN_TAC `x:real^1` THEN
      MATCH_MP_TAC(TAUT `(b /\ c ==> a) ==> ~a ==> ~b \/ ~c`) THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN
  EXISTS_TAC
   `{x | ~(l2_fourier_inv (\x. --Cx(&1) * l2_fourier f x) x =
           --Cx(&1) * l2_fourier_inv (l2_fourier f) x)} UNION
    {x | ~(l2_fourier_inv (l2_fourier f) x = f x)}` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[NEGLIGIBLE_UNION_EQ] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`l2_fourier f`; `--Cx(&1)`] L2_FOURIER_INV_CMUL) THEN
      ASM_SIMP_TAC[L2_FOURIER_IN_L2];
      MATCH_MP_TAC L2_FOURIER_INV_L2_FOURIER THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNION] THEN
    X_GEN_TAC `x:real^1` THEN
    MATCH_MP_TAC(TAUT `(b /\ c ==> a) ==> ~a ==> ~b \/ ~c`) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING]);;

let HILBERT_TRANSFORM_CMUL = prove
 (`!f c. f IN complex_l2
         ==> negligible {x | ~(hilbert_transform (\x. c * f x) x =
                               c * hilbert_transform f x)}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[hilbert_transform] THEN
  SUBGOAL_THEN
   `l2_fourier_inv (hilbert_multiplier (l2_fourier (\x. c * f x))) =
    l2_fourier_inv (\x. c * hilbert_multiplier (l2_fourier f) x)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC L2_FOURIER_INV_CONG THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN
    EXISTS_TAC `{x | ~(l2_fourier (\x. c * f x) x = c * l2_fourier f x)}` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`f:real^1->complex`; `c:complex`] L2_FOURIER_CMUL) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; IN_ELIM_THM; hilbert_multiplier] THEN
      X_GEN_TAC `x:real^1` THEN
      MATCH_MP_TAC(TAUT `(b ==> a) ==> ~a ==> ~b`) THEN
      DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING];
    MP_TAC(ISPECL [`hilbert_multiplier (l2_fourier f)`; `c:complex`]
      L2_FOURIER_INV_CMUL) THEN
    ASM_SIMP_TAC[HILBERT_MULTIPLIER_IN_L2; L2_FOURIER_IN_L2]]);;

(* ------------------------------------------------------------------------- *)
(* Hilbert pairs: scalar multiples and rotation.                             *)
(* ------------------------------------------------------------------------- *)

(* PDE.Analysis.IsHilbertPair.const_mul. *)
let IS_HILBERT_PAIR_CONST_MUL = prove
 (`!w v. is_hilbert_pair w v
         ==> !a. is_hilbert_pair (\x. a * w x) (\x. a * v x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[is_hilbert_pair] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:real^1->complex` STRIP_ASSUME_TAC) THEN
  X_GEN_TAC `a:real` THEN EXISTS_TAC `\x. Cx a * (f:real^1->complex) x` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC COMPLEX_L2_CMUL THEN ASM_REWRITE_TAC[ETA_AX];
    MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN
    EXISTS_TAC `{x | ~(Cx(w(drop x)) = (f:real^1->complex) x)}` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM; CX_MUL] THEN MESON_TAC[];
    MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN
    EXISTS_TAC
     `{x | ~(Cx(v(drop x)) = hilbert_transform f x)} UNION
      {x | ~(hilbert_transform (\x. Cx a * f x) x =
             Cx a * hilbert_transform f x)}` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[NEGLIGIBLE_UNION_EQ] THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`f:real^1->complex`; `Cx a`] HILBERT_TRANSFORM_CMUL) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNION; CX_MUL] THEN MESON_TAC[]]]);;

(* PDE.Analysis.IsHilbertPair.rotate. *)
let IS_HILBERT_PAIR_ROTATE = prove
 (`!w v. is_hilbert_pair w v ==> is_hilbert_pair v (\x. --(w x))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[is_hilbert_pair] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:real^1->complex` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `hilbert_transform f` THEN
  ASM_SIMP_TAC[HILBERT_TRANSFORM_L2] THEN
  MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN
  EXISTS_TAC
   `{x | ~(Cx(w(drop x)) = (f:real^1->complex) x)} UNION
    {x | ~(hilbert_transform (hilbert_transform f) x = --(f x))}` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[NEGLIGIBLE_UNION_EQ] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HILBERT_TRANSFORM_SQ THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNION; CX_NEG] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Translation: the L^2 Fourier transform turns x |-> f(x - a) into the      *)
(* modulation by cexp(-2 pi i a xi), which commutes with the Hilbert symbol. *)
(* ------------------------------------------------------------------------- *)

let SCHWARTZ_MODULATE_KERNEL = prove
 (`!h a. schwartz h
         ==> schwartz (\t. cexp(--(Cx(&2 * pi) * ii * Cx t * Cx a)) * h t)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `--(&2 * pi * a)` o
              MATCH_MP SCHWARTZ_MODULATE) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `t:real` THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[CX_NEG; CX_MUL] THEN CONV_TAC COMPLEX_RING);;

let FOURIER_INTEGRAL_MODULATE = prove
 (`!h a xi. fourier_integral
              (\t. cexp(--(Cx(&2 * pi) * ii * Cx t * Cx a)) * h t) xi =
            fourier_integral h (xi + a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[fourier_integral] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:real^1` THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC; GSYM CEXP_ADD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[CX_ADD] THEN CONV_TAC COMPLEX_RING);;

let MEASURABLE_MODULATION_KERNEL = prove
 (`!b. (\x. cexp(--(Cx(&2 * pi) * ii * Cx(drop x) * Cx b)))
       measurable_on (:real^1)`,
  GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON THEN
  SUBGOAL_THEN
   `(\x:real^1. cexp(--(Cx(&2 * pi) * ii * Cx(drop x) * Cx b))) =
    cexp o (\x. --(Cx(&2 * pi) * ii * Cx(drop x) * Cx b))`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN REWRITE_TAC[CONTINUOUS_ON_CEXP] THEN
  MATCH_MP_TAC CONTINUOUS_ON_NEG THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN
  REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN
  REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN
  REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
  MATCH_MP_TAC CONTINUOUS_ON_CX_DROP THEN REWRITE_TAC[CONTINUOUS_ON_ID]);;

let L2_FOURIER_TRANSLATE = prove
 (`!f a. f IN complex_l2
         ==> negligible
              {x | ~(l2_fourier (\x. f(x - a)) x =
                     cexp(--(Cx(&2 * pi) * ii * Cx(drop x) * Cx(drop a))) *
                     l2_fourier f x)}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP L2_FOURIER) THEN
  MP_TAC(ISPECL
   [`\x. (f:real^1->complex)(x - a)`;
    `\x. cexp(--(Cx(&2 * pi) * ii * Cx(drop x) * Cx(drop a))) *
         l2_fourier f x`] L2_FOURIER_UNIQUE) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`\x:real^1. cexp(--(Cx(&2 * pi) * ii * Cx(drop x) * Cx(drop a)))`;
      `l2_fourier f`] COMPLEX_L2_BOUNDED_MUL) THEN
    ASM_REWRITE_TAC[MEASURABLE_MODULATION_KERNEL; SCALED_KERNEL_NORM;
                    REAL_LE_REFL];
    ALL_TAC] THEN
  X_GEN_TAC `h:real->complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `integral (:real^1)
      (\x. (f:real^1->complex)(x - a) * fourier_integral h (drop x)) =
    integral (:real^1) (\x. f x * fourier_integral h (drop x + drop a))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL
     [`\x. (f:real^1->complex) x * fourier_integral h (drop x + drop a)`;
      `(:real^1)`; `--a:real^1`] INTEGRAL_TRANSLATION) THEN
    REWRITE_TAC[TRANSLATION_UNIV] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:real^1` THEN
    BINOP_TAC THENL
     [AP_TERM_TAC THEN VECTOR_ARITH_TAC;
      AP_TERM_TAC THEN REWRITE_TAC[DROP_ADD; DROP_NEG] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM FOURIER_INTEGRAL_MODULATE] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `\t. cexp(--(Cx(&2 * pi) * ii * Cx t * Cx(drop a))) * h t`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC SCHWARTZ_MODULATE_KERNEL THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
  CONV_TAC COMPLEX_RING);;

let HILBERT_TRANSFORM_TRANSLATE = prove
 (`!f a. f IN complex_l2
         ==> negligible {x | ~(hilbert_transform (\x. f(x - a)) x =
                               hilbert_transform f (x - a))}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x. (f:real^1->complex)(x - a)) IN complex_l2`
  ASSUME_TAC THENL
   [MATCH_MP_TAC COMPLEX_L2_TRANSLATE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `hilbert_transform f IN complex_l2` ASSUME_TAC THENL
   [MATCH_MP_TAC HILBERT_TRANSFORM_L2 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `hilbert_transform (\x. (f:real^1->complex)(x - a)) IN complex_l2`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HILBERT_TRANSFORM_L2 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(\x. hilbert_transform f (x - a)) IN complex_l2`
  ASSUME_TAC THENL
   [MATCH_MP_TAC COMPLEX_L2_TRANSLATE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN
  EXISTS_TAC
   `{x | ~(l2_fourier_inv
             (l2_fourier (hilbert_transform (\x. f(x - a)))) x =
           hilbert_transform (\x. (f:real^1->complex)(x - a)) x)} UNION
    {x | ~(l2_fourier_inv (l2_fourier (\x. hilbert_transform f (x - a))) x =
           hilbert_transform f (x - a))}` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[NEGLIGIBLE_UNION_EQ] THEN CONJ_TAC THENL
     [MP_TAC(ISPEC `hilbert_transform (\x. (f:real^1->complex)(x - a))`
        L2_FOURIER_INV_L2_FOURIER) THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPEC `\x. hilbert_transform (f:real^1->complex) (x - a)`
        L2_FOURIER_INV_L2_FOURIER) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `l2_fourier_inv
      (l2_fourier (hilbert_transform (\x. (f:real^1->complex)(x - a)))) =
    l2_fourier_inv (l2_fourier (\x. hilbert_transform f (x - a)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC L2_FOURIER_INV_CONG THEN
    MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN
    EXISTS_TAC
     `{x | ~(l2_fourier (hilbert_transform (\x. f(x - a))) x =
             hilbert_multiplier
               (l2_fourier (\x. (f:real^1->complex)(x - a))) x)} UNION
      {x | ~(l2_fourier (\x. f(x - a)) x =
             cexp(--(Cx(&2 * pi) * ii * Cx(drop x) * Cx(drop a))) *
             l2_fourier f x)} UNION
      {x | ~(l2_fourier (\x. hilbert_transform f (x - a)) x =
             cexp(--(Cx(&2 * pi) * ii * Cx(drop x) * Cx(drop a))) *
             l2_fourier (hilbert_transform f) x)} UNION
      {x | ~(l2_fourier (hilbert_transform f) x =
             hilbert_multiplier (l2_fourier f) x)}` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[NEGLIGIBLE_UNION_EQ] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC L2_FOURIER_HILBERT_TRANSFORM THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC L2_FOURIER_TRANSLATE THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC L2_FOURIER_TRANSLATE THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC L2_FOURIER_HILBERT_TRANSFORM THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNION; hilbert_multiplier] THEN
      X_GEN_TAC `x:real^1` THEN
      MATCH_MP_TAC(TAUT `(b /\ c /\ d /\ e ==> a)
                         ==> ~a ==> ~b \/ ~c \/ ~d \/ ~e`) THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING];
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNION] THEN MESON_TAC[]]);;

(* PDE.Analysis.IsHilbertPair.translate. *)
let IS_HILBERT_PAIR_TRANSLATE = prove
 (`!w v. is_hilbert_pair w v
         ==> !a. is_hilbert_pair (\x. w(x - a)) (\x. v(x - a))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[is_hilbert_pair] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:real^1->complex` STRIP_ASSUME_TAC) THEN
  X_GEN_TAC `a:real` THEN
  EXISTS_TAC `\x. (f:real^1->complex)(x - lift a)` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC COMPLEX_L2_TRANSLATE THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN
    EXISTS_TAC `IMAGE (\x:real^1. lift a + x)
                      {x | ~(Cx(w(drop x)) = (f:real^1->complex) x)}` THEN
    ASM_SIMP_TAC[NEGLIGIBLE_TRANSLATION] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN
    X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN EXISTS_TAC `x - lift a` THEN
    ASM_REWRITE_TAC[DROP_SUB; LIFT_DROP] THEN VECTOR_ARITH_TAC;
    MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN
    EXISTS_TAC
     `IMAGE (\x:real^1. lift a + x)
            {x | ~(Cx(v(drop x)) = hilbert_transform f x)} UNION
      {x | ~(hilbert_transform (\x. (f:real^1->complex)(x - lift a)) x =
             hilbert_transform f (x - lift a))}` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[NEGLIGIBLE_UNION_EQ] THEN
      ASM_SIMP_TAC[NEGLIGIBLE_TRANSLATION] THEN
      MATCH_MP_TAC HILBERT_TRANSFORM_TRANSLATE THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNION; IN_IMAGE] THEN
      X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN
      ASM_CASES_TAC
       `hilbert_transform (\x. (f:real^1->complex)(x - lift a)) x =
        hilbert_transform f (x - lift a)` THEN
      ASM_REWRITE_TAC[] THEN EXISTS_TAC `x - lift a` THEN
      REWRITE_TAC[DROP_SUB; LIFT_DROP] THEN
      CONJ_TAC THENL [VECTOR_ARITH_TAC; ASM_MESON_TAC[]]]]);;

(* PDE.Analysis.IsHilbertPair.memLp_right. *)
let IS_HILBERT_PAIR_MEMLP_RIGHT = prove
 (`!w v. is_hilbert_pair w v
         ==> (\x. lift(v(drop x))) IN lspace (:real^1) (&2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[is_hilbert_pair] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:real^1->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `hilbert_transform f IN complex_l2` MP_TAC THENL
   [MATCH_MP_TAC HILBERT_TRANSFORM_L2 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[complex_l2; lspace; IN_ELIM_THM] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] MEASURABLE_ON_SPIKE) THEN
    MAP_EVERY EXISTS_TAC
     [`\x. lift(Re(hilbert_transform (f:real^1->complex) x))`;
      `{x | ~(Cx(v(drop x)) = hilbert_transform (f:real^1->complex) x)}`] THEN
    ASM_REWRITE_TAC[IN_DIFF; IN_UNIV; IN_ELIM_THM] THEN CONJ_TAC THENL
     [X_GEN_TAC `x:real^1` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[RE_CX];
      UNDISCH_TAC
       `hilbert_transform (f:real^1->complex) measurable_on (:real^1)` THEN
      GEN_REWRITE_TAC LAND_CONV [MEASURABLE_ON_COMPONENTWISE] THEN
      DISCH_THEN(MP_TAC o SPEC `1`) THEN
      REWRITE_TAC[RE_DEF; DIMINDEX_2; ARITH]];
    MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] INTEGRABLE_SPIKE) THEN
    MAP_EVERY EXISTS_TAC
     [`\x. lift(norm(hilbert_transform (f:real^1->complex) x) rpow &2)`;
      `{x | ~(Cx(v(drop x)) = hilbert_transform (f:real^1->complex) x)}`] THEN
    ASM_REWRITE_TAC[IN_DIFF; IN_UNIV; IN_ELIM_THM] THEN
    X_GEN_TAC `x:real^1` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[NORM_LIFT; COMPLEX_NORM_CX]]);;

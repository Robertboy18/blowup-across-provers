(* ========================================================================= *)
(* The Fourier transform with Mathlib's normalization: Schwartz inversion,   *)
(* the multiplication formula on L^1, and uniqueness in L^2 from the         *)
(* pairings with Schwartz functions (used for l2_fourier and l2_fourier_inv  *)
(* of pde_hilbert.ml).                                                       *)
(*                                                                           *)
(* The library's fourier (Autoformalization/fourier_transform.ml) has the    *)
(* symmetric normalization                                                   *)
(*   fourier f y = 1/sqrt(2 pi) integral e^(-i x y) f(x) dx,                 *)
(* so fourier_integral f xi = sqrt(2 pi) fourier f (2 pi xi).                *)
(* ========================================================================= *)

needs "Autoformalization/fourier_transform.ml";;

(* ------------------------------------------------------------------------- *)
(* The two normalizations, and Schwartz functions.                           *)
(* ------------------------------------------------------------------------- *)

let FOURIER_INTEGRAL_ALT = prove
 (`!f xi. fourier_integral f xi =
          Cx(sqrt(&2 * pi)) * fourier f (&2 * pi * xi)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM INNER_INT_FOURIER; fourier_integral] THEN
  AP_TERM_TAC THEN ABS_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[CX_MUL] THEN
  CONV_TAC COMPLEX_RING);;

let FOURIER_INTEGRAL_INV_ALT = prove
 (`!f x. fourier_integral_inv f x =
         Cx(sqrt(&2 * pi)) * fourier f (--(&2 * pi * x))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM INNER_INT_FOURIER; fourier_integral_inv] THEN
  AP_TERM_TAC THEN ABS_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  AP_TERM_TAC THEN REWRITE_TAC[CX_MUL; CX_NEG] THEN CONV_TAC COMPLEX_RING);;

let FOURIER_INTEGRAL_INV_REFLECT = prove
 (`!f x. fourier_integral_inv f x = fourier_integral f (--x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[fourier_integral; fourier_integral_inv] THEN
  AP_TERM_TAC THEN ABS_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  AP_TERM_TAC THEN REWRITE_TAC[CX_NEG] THEN CONV_TAC COMPLEX_RING);;

let SCHWARTZ_FOURIER_INTEGRAL = prove
 (`!h. schwartz h ==> schwartz (fourier_integral h)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `fourier_integral h =
    (\x. Cx(sqrt(&2 * pi)) * (\x. fourier h (&0 + (&2 * pi) * x)) x)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; FOURIER_INTEGRAL_ALT; REAL_ADD_LID;
                REAL_MUL_ASSOC];
    MATCH_MP_TAC SCHWARTZ_CMUL THEN MATCH_MP_TAC SCHWARTZ_AFFINE THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[SCHWARTZ_FOURIER];
                    MP_TAC PI_POS THEN REAL_ARITH_TAC]]);;

let SCHWARTZ_FOURIER_INTEGRAL_INV = prove
 (`!h. schwartz h ==> schwartz (fourier_integral_inv h)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `fourier_integral_inv h =
    (\x. Cx(sqrt(&2 * pi)) * (\x. fourier h (&0 + (--(&2 * pi)) * x)) x)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; FOURIER_INTEGRAL_INV_ALT; REAL_ADD_LID;
                REAL_MUL_LNEG; REAL_MUL_ASSOC];
    MATCH_MP_TAC SCHWARTZ_CMUL THEN MATCH_MP_TAC SCHWARTZ_AFFINE THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[SCHWARTZ_FOURIER];
                    MP_TAC PI_POS THEN REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Fourier inversion for Schwartz functions, in both orders.                 *)
(* ------------------------------------------------------------------------- *)

let FOURIER_INTEGRAL_INVERSION = prove
 (`!h x. schwartz h ==> fourier_integral_inv (fourier_integral h) x = h x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real->complex`; `x:real`] FOURIER_284C_INVERSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[fourier_integral_inv; FOURIER_INTEGRAL_ALT] THEN
  ABBREV_TAC
   `ff = \y:real^1. cexp(ii * Cx x * Cx(drop y)) * fourier h (drop y)` THEN
  SUBGOAL_THEN `(ff:real^1->complex) integrable_on (:real^1)` ASSUME_TAC THENL
   [EXPAND_TAC "ff" THEN MATCH_MP_TAC FOURIER_INV_MODULATED_INTEGRABLE THEN
    ASM_SIMP_TAC[SCHWARTZ_FHAT_ABSINT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\xi:real^1. cexp(Cx(&2 * pi) * ii * Cx x * Cx(drop xi)) *
                 Cx(sqrt(&2 * pi)) * fourier h (&2 * pi * drop xi)) =
    (\xi. Cx(sqrt(&2 * pi)) * ff((&2 * pi) % xi + vec 0))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `t:real^1` THEN EXPAND_TAC "ff" THEN
    REWRITE_TAC[DROP_ADD; DROP_CMUL; DROP_VEC; REAL_ADD_RID] THEN
    REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
    SUBGOAL_THEN
     `Cx(&2 * pi) * ii * Cx x * Cx(drop t) =
      ii * Cx x * Cx(&2 * pi * drop t)`
    SUBST1_TAC THENL
     [REWRITE_TAC[CX_MUL] THEN CONV_TAC COMPLEX_RING;
      CONV_TAC COMPLEX_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\xi:real^1. ff((&2 * pi) % xi + vec 0):complex) integrable_on (:real^1)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRABLE_DILATE_UNIV THEN ASM_REWRITE_TAC[] THEN
    MP_TAC PI_POS THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\xi:real^1. ff((&2 * pi) % xi + vec 0):complex`;
                 `(:real^1)`; `Cx(sqrt(&2 * pi))`] INTEGRAL_COMPLEX_LMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`ff:real^1->complex`; `&2 * pi`; `vec 0:real^1`]
    INTEGRAL_DILATE_UNIV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MP_TAC PI_POS THEN REAL_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `abs(&2 * pi) = &2 * pi` SUBST1_TAC THENL
   [MP_TAC PI_POS THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_CMUL; GSYM CX_INV_2PI_SQRT] THEN CONV_TAC COMPLEX_RING);;

let FOURIER_INTEGRAL_INV_EQ_REFLECT = prove
 (`!h x. fourier_integral_inv h x = fourier_integral (\t. h(--t)) x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[fourier_integral; fourier_integral_inv] THEN
  MP_TAC(ISPEC `\t. cexp(Cx(&2 * pi) * ii * Cx x * Cx t) * (h:real->complex) t`
    INTEGRAL_REFLECT_R) THEN
  REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_TERM_TAC THEN ABS_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  AP_TERM_TAC THEN REWRITE_TAC[CX_NEG] THEN CONV_TAC COMPLEX_RING);;

let FOURIER_INTEGRAL_INVERSION_ALT = prove
 (`!h x. schwartz h ==> fourier_integral (fourier_integral_inv h) x = h x`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[REAL_ARITH `x = --(--x)`] THEN
  REWRITE_TAC[GSYM FOURIER_INTEGRAL_INV_REFLECT] THEN
  REWRITE_TAC[REAL_NEG_NEG] THEN
  SUBGOAL_THEN `fourier_integral_inv h = fourier_integral (\t. h(--t))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; FOURIER_INTEGRAL_INV_EQ_REFLECT]; ALL_TAC] THEN
  ASM_SIMP_TAC[FOURIER_INTEGRAL_INVERSION; SCHWARTZ_REFLECT; REAL_NEG_NEG]);;

(* ------------------------------------------------------------------------- *)
(* The multiplication formula for integrable functions (the library's        *)
(* FOURIER_283O with the kernel e^(-i c x y)).                               *)
(* ------------------------------------------------------------------------- *)

let CEXP_SCALED_FSTSND_CONTINUOUS = prove
 (`!c. (\z:real^(1,1)finite_sum.
          cexp(--(Cx c * ii * Cx(drop(fstcart z)) * Cx(drop(sndcart z)))))
       continuous_on (:real^(1,1)finite_sum)`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `(\z:real^(1,1)finite_sum.
        cexp(--(Cx c * ii * Cx(drop(fstcart z)) * Cx(drop(sndcart z))))) =
    cexp o (\z. --(Cx c * ii * Cx(drop(fstcart z)) * Cx(drop(sndcart z))))`
   SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN REWRITE_TAC[CONTINUOUS_ON_CEXP] THEN
  MATCH_MP_TAC CONTINUOUS_ON_NEG THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN
  REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN
  REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN CONJ_TAC THEN
  MATCH_MP_TAC CONTINUOUS_ON_CX_DROP THEN
  MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN
  REWRITE_TAC[LINEAR_FSTCART; LINEAR_SNDCART]);;

let SCALED_KERNEL_NORM = prove
 (`!c a b. norm(cexp(--(Cx c * ii * Cx a * Cx b))) = &1`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `--(Cx c * ii * Cx a * Cx b) = --(ii * Cx(c * a) * Cx b)`
  SUBST1_TAC THENL
   [REWRITE_TAC[CX_MUL] THEN CONV_TAC COMPLEX_RING;
    REWRITE_TAC[FOURIER_KERNEL_NORM]]);;

let SCALED_MODULATION_ABSINT = prove
 (`!(g:real->complex) c a.
     (\z. g(drop z)) absolutely_integrable_on (:real^1)
     ==> (\y. cexp(--(Cx c * ii * Cx(drop y) * Cx a)) * g(drop y))
         absolutely_integrable_on (:real^1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!y:real^1. --(Cx c * ii * Cx(drop y) * Cx a) =
               --(ii * Cx(c * a) * Cx(drop y))`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN REWRITE_TAC[CX_MUL] THEN CONV_TAC COMPLEX_RING;
    ASM_SIMP_TAC[FOURIER_MODULATION_ABSINT]]);;

let SCALED_2D_ABSINT = prove
 (`!(f:real->complex) (g:real->complex) c.
     (\z. f(drop z)) absolutely_integrable_on (:real^1) /\
     (\z. g(drop z)) absolutely_integrable_on (:real^1)
     ==> (\z:real^(1,1)finite_sum.
            f(drop(fstcart z)) *
            cexp(--(Cx c * ii * Cx(drop(fstcart z)) * Cx(drop(sndcart z)))) *
            g(drop(sndcart z))) absolutely_integrable_on
              (:real^(1,1)finite_sum)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
    `(\x:real^1. lift(norm((g:real->complex)(drop x))))
     integrable_on (:real^1)`
   ASSUME_TAC THENL
   [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
    UNDISCH_TAC `(\z. (g:real->complex)(drop z)) absolutely_integrable_on
      (:real^1)` THEN
    DISCH_THEN(MP_TAC o MATCH_MP ABSOLUTELY_INTEGRABLE_NORM) THEN
      REWRITE_TAC[o_DEF];
    ALL_TAC] THEN
  SUBGOAL_THEN
    `(\x:real^1. lift(norm((f:real->complex)(drop x))))
     integrable_on (:real^1)`
   ASSUME_TAC THENL
   [MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
    UNDISCH_TAC `(\z. (f:real->complex)(drop z)) absolutely_integrable_on
      (:real^1)` THEN
    DISCH_THEN(MP_TAC o MATCH_MP ABSOLUTELY_INTEGRABLE_NORM) THEN
      REWRITE_TAC[o_DEF];
    ALL_TAC] THEN
  MP_TAC(ISPEC
   `\z:real^(1,1)finite_sum. f(drop(fstcart z)) *
       cexp(--(Cx c * ii * Cx(drop(fstcart z)) * Cx(drop(sndcart z)))) *
         g(drop(sndcart z))`
   (INST_TYPE [`:1`,`:M`; `:1`,`:N`] FUBINI_TONELLI)) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC MEASURABLE_ON_COMPLEX_MUL THEN CONJ_TAC THENL
     [MP_TAC(INST_TYPE [`:1`,`:M`; `:1`,`:N`; `:2`,`:P`]
        (ISPEC `\w:real^1. (f:real->complex)(drop w)`
          MEASURABLE_ON_COMPOSE_FSTCART)) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE;
        INTEGRABLE_IMP_MEASURABLE];
      MATCH_MP_TAC MEASURABLE_ON_COMPLEX_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON THEN
        REWRITE_TAC[CEXP_SCALED_FSTSND_CONTINUOUS];
        MP_TAC(INST_TYPE [`:1`,`:M`; `:1`,`:N`; `:2`,`:P`]
          (ISPEC `\w:real^1. (g:real->complex)(drop w)`
            MEASURABLE_ON_COMPOSE_SNDCART)) THEN
        REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE;
          INTEGRABLE_IMP_MEASURABLE]]];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `{x:real^1 | ~((\y. f(drop x) *
                     cexp(--(Cx c * ii * Cx(drop x) * Cx(drop y))) * g(drop y))
                    absolutely_integrable_on (:real^1))} = {}`
     (fun th -> REWRITE_TAC[th; NEGLIGIBLE_EMPTY]) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
    X_GEN_TAC `x:real^1` THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_COMPLEX_LMUL THEN
    SUBGOAL_THEN
     `!y:real^1. Cx c * ii * Cx(drop x) * Cx(drop y) =
                 Cx c * ii * Cx(drop y) * Cx(drop x)`
     (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN CONV_TAC COMPLEX_RING;
      ASM_SIMP_TAC[SCALED_MODULATION_ABSINT]];
    SUBGOAL_THEN
     `!x:real^1. integral (:real^1)
          (\y. lift(norm(f(drop x) *
                cexp(--(Cx c * ii * Cx(drop x) * Cx(drop y))) * g(drop y)))) =
          norm(f(drop x)) % integral (:real^1) (\y. lift(norm(g(drop y))))`
     (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN
       REWRITE_TAC[COMPLEX_NORM_MUL; SCALED_KERNEL_NORM; REAL_MUL_LID] THEN
      REWRITE_TAC[LIFT_CMUL] THEN MATCH_MP_TAC INTEGRAL_CMUL THEN
        ASM_REWRITE_TAC[];
      ONCE_REWRITE_TAC[CMUL_LIFT_SWAP] THEN MATCH_MP_TAC INTEGRABLE_CMUL THEN
      ASM_REWRITE_TAC[]]]);;

let SCALED_FUBINI_DIR1 = prove
 (`!(f:real->complex) (g:real->complex) c.
     (\z. f(drop z)) absolutely_integrable_on (:real^1) /\
     (\z. g(drop z)) absolutely_integrable_on (:real^1)
     ==> integral (:real^(1,1)finite_sum)
           (\z. f(drop(fstcart z)) *
                cexp(--(Cx c * ii * Cx(drop(fstcart z)) *
                        Cx(drop(sndcart z)))) *
                g(drop(sndcart z))) =
         integral (:real^1)
           (\x. f(drop x) *
                integral (:real^1)
                  (\y. cexp(--(Cx c * ii * Cx(drop y) * Cx(drop x))) *
                       g(drop y)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC
   `\z:real^(1,1)finite_sum. f(drop(fstcart z)) *
       cexp(--(Cx c * ii * Cx(drop(fstcart z)) * Cx(drop(sndcart z)))) *
         g(drop(sndcart z))`
   (INST_TYPE [`:1`,`:M`; `:1`,`:N`] FUBINI_INTEGRAL)) THEN
  ASM_SIMP_TAC[SCALED_2D_ABSINT] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  SUBGOAL_THEN
   `(\y:real^1. f(drop x) * cexp(--(Cx c * ii * Cx(drop x) * Cx(drop y))) *
                g(drop y)) =
    (\y. f(drop x) * cexp(--(Cx c * ii * Cx(drop y) * Cx(drop x))) *
         g(drop y))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `t:real^1` THEN
    SUBGOAL_THEN `Cx c * ii * Cx(drop x) * Cx(drop t) =
                  Cx c * ii * Cx(drop t) * Cx(drop x)` SUBST1_TAC THENL
     [CONV_TAC COMPLEX_RING; REFL_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\y:real^1. cexp(--(Cx c * ii * Cx(drop y) * Cx(drop x))) *
                             (g:real->complex)(drop y)`;
                 `(:real^1)`; `(f:real->complex)(drop x)`]
    INTEGRAL_COMPLEX_LMUL) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
  ASM_SIMP_TAC[SCALED_MODULATION_ABSINT]);;

let SCALED_FUBINI_DIR2 = prove
 (`!(f:real->complex) (g:real->complex) c.
     (\z. f(drop z)) absolutely_integrable_on (:real^1) /\
     (\z. g(drop z)) absolutely_integrable_on (:real^1)
     ==> integral (:real^(1,1)finite_sum)
           (\z. f(drop(fstcart z)) *
                cexp(--(Cx c * ii * Cx(drop(fstcart z)) *
                        Cx(drop(sndcart z)))) *
                g(drop(sndcart z))) =
         integral (:real^1)
           (\y. integral (:real^1)
                  (\x. cexp(--(Cx c * ii * Cx(drop x) * Cx(drop y))) *
                       f(drop x)) *
                g(drop y))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC
   `\z:real^(1,1)finite_sum. f(drop(fstcart z)) *
       cexp(--(Cx c * ii * Cx(drop(fstcart z)) * Cx(drop(sndcart z)))) *
         g(drop(sndcart z))`
   (INST_TYPE [`:1`,`:M`; `:1`,`:N`] FUBINI_INTEGRAL_ALT)) THEN
  ASM_SIMP_TAC[SCALED_2D_ABSINT] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN
  AP_TERM_TAC THEN ABS_TAC THEN
  SUBGOAL_THEN
   `(\x:real^1. f(drop x) * cexp(--(Cx c * ii * Cx(drop x) * Cx(drop y))) *
                g(drop y)) =
    (\x. (cexp(--(Cx c * ii * Cx(drop x) * Cx(drop y))) * f(drop x)) *
         g(drop y))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\x:real^1. cexp(--(Cx c * ii * Cx(drop x) * Cx(drop y))) *
                             (f:real->complex)(drop x)`;
                 `(:real^1)`; `(g:real->complex)(drop y)`]
    INTEGRAL_COMPLEX_RMUL) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
  ASM_SIMP_TAC[SCALED_MODULATION_ABSINT]);;

let SCALED_MULTIPLICATION = prove
 (`!(f:real->complex) (g:real->complex) c.
     (\z. f(drop z)) absolutely_integrable_on (:real^1) /\
     (\z. g(drop z)) absolutely_integrable_on (:real^1)
     ==> integral (:real^1)
           (\x. f(drop x) *
                integral (:real^1)
                  (\y. cexp(--(Cx c * ii * Cx(drop y) * Cx(drop x))) *
                       g(drop y))) =
         integral (:real^1)
           (\y. integral (:real^1)
                  (\x. cexp(--(Cx c * ii * Cx(drop x) * Cx(drop y))) *
                       f(drop x)) *
                g(drop y))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real->complex`; `g:real->complex`; `c:real`]
    SCALED_FUBINI_DIR1) THEN
  MP_TAC(ISPECL [`f:real->complex`; `g:real->complex`; `c:real`]
    SCALED_FUBINI_DIR2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN(ACCEPT_TAC o SYM));;

let FOURIER_INTEGRAL_INV_SCALED = prove
 (`!g x. fourier_integral_inv g x =
         integral (:real^1)
           (\y. cexp(--(Cx(--(&2 * pi)) * ii * Cx(drop y) * Cx x)) *
                g(drop y))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[fourier_integral_inv] THEN
  AP_TERM_TAC THEN ABS_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  AP_TERM_TAC THEN REWRITE_TAC[CX_NEG] THEN CONV_TAC COMPLEX_RING);;

let FOURIER_INTEGRAL_MULTIPLICATION = prove
 (`!(f:real->complex) (g:real->complex).
     (\z. f(drop z)) absolutely_integrable_on (:real^1) /\
     (\z. g(drop z)) absolutely_integrable_on (:real^1)
     ==> integral (:real^1) (\x. f(drop x) * fourier_integral g (drop x)) =
         integral (:real^1) (\x. fourier_integral f (drop x) * g(drop x))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[fourier_integral] THEN
  MATCH_MP_TAC SCALED_MULTIPLICATION THEN ASM_REWRITE_TAC[]);;

let FOURIER_INTEGRAL_INV_MULTIPLICATION = prove
 (`!(f:real->complex) (g:real->complex).
     (\z. f(drop z)) absolutely_integrable_on (:real^1) /\
     (\z. g(drop z)) absolutely_integrable_on (:real^1)
     ==> integral (:real^1)
           (\x. f(drop x) * fourier_integral_inv g (drop x)) =
         integral (:real^1)
           (\x. fourier_integral_inv f (drop x) * g(drop x))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FOURIER_INTEGRAL_INV_SCALED] THEN
  MATCH_MP_TAC SCALED_MULTIPLICATION THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* An L^2 function is determined a.e. by its pairings with Schwartz          *)
(* functions.                                                                *)
(* ------------------------------------------------------------------------- *)

let L2_SCHWARTZ_PRODUCT_INTEGRABLE = prove
 (`!(f:real^1->complex) h.
     f IN lspace (:real^1) (&2) /\ schwartz h
     ==> (\x. f x * h(drop x)) integrable_on (:real^1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`(:real^1)`; `f:real^1->complex`;
                 `\x:real^1. cnj(h(drop x):complex)`]
    L2_CNJ_PRODUCT_INTEGRABLE) THEN
  REWRITE_TAC[CNJ_CNJ] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC LSPACE_CNJ THEN ASM_SIMP_TAC[SCHWARTZ_L2]);;

let L2_SCHWARTZ_UNIQUE = prove
 (`!g:real^1->complex.
     g IN lspace (:real^1) (&2) /\
     (!h. schwartz h ==> integral (:real^1) (\x. g x * h(drop x)) = Cx(&0))
     ==> negligible {x | ~(g x = Cx(&0))}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`(:real^1)`; `&2`; `g:real^1->complex`] LNORM_EQ_0) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[IN_UNIV; COMPLEX_VEC_0] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ABBREV_TAC `N = lnorm (:real^1) (&2) (g:real^1->complex)` THEN
  SUBGOAL_THEN `&0 <= N` ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN MATCH_MP_TAC LNORM_POS_LE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `N = &0` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < N` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPEC `\x:real^1. cnj((g:real^1->complex) x)`
    LSPACE_APPROXIMATE_SCHWARTZ) THEN
  ANTS_TAC THENL [MATCH_MP_TAC LSPACE_CNJ THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `N / &2`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:real->complex` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(\x. h(drop x):complex) IN lspace (:real^1) (&2)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[SCHWARTZ_L2]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. (g:real^1->complex) x - cnj(h(drop x))) IN lspace (:real^1) (&2)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LSPACE_SUB THEN ASM_REWRITE_TAC[REAL_POS] THEN
    MATCH_MP_TAC LSPACE_CNJ THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `lnorm (:real^1) (&2) (\x. (g:real^1->complex) x - cnj(h(drop x))) =
    lnorm (:real^1) (&2) (\x. cnj(g x) - h(drop x))`
  ASSUME_TAC THENL
   [REWRITE_TAC[lnorm] THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    AP_TERM_TAC THEN ABS_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN
    AP_TERM_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM COMPLEX_NORM_CNJ] THEN
    REWRITE_TAC[CNJ_SUB; CNJ_CNJ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `Cx(N pow 2) =
    lproduct (:real^1) (g:real^1->complex) (\x. g x - cnj(h(drop x)))`
  ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN ASM_SIMP_TAC[GSYM LPRODUCT_SELF_LNORM] THEN
    REWRITE_TAC[lproduct; CNJ_SUB; CNJ_CNJ; COMPLEX_SUB_LDISTRIB] THEN
    ASM_SIMP_TAC[INTEGRAL_SUB; L2_CNJ_PRODUCT_INTEGRABLE;
                 L2_SCHWARTZ_PRODUCT_INTEGRABLE; COMPLEX_SUB_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `N * lnorm (:real^1) (&2) (\x. (g:real^1->complex) x - cnj(h(drop x))) <
    N * (N / &2)`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`(:real^1)`; `g:real^1->complex`;
                 `\x. (g:real^1->complex) x - cnj(h(drop x))`]
    LPRODUCT_CAUCHY_SCHWARZ) THEN
  ASM_SIMP_TAC[L2_CNJ_PRODUCT_INTEGRABLE] THEN
  UNDISCH_TAC
   `Cx(N pow 2) =
    lproduct (:real^1) (g:real^1->complex) (\x. g x - cnj(h(drop x)))` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[COMPLEX_NORM_CX] THEN
  MP_TAC(SPECL [`N:real`; `N:real`] REAL_LT_MUL) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let L2_SCHWARTZ_UNIQUE_EQ = prove
 (`!f g:real^1->complex.
     f IN lspace (:real^1) (&2) /\ g IN lspace (:real^1) (&2) /\
     (!h. schwartz h
          ==> integral (:real^1) (\x. f x * h(drop x)) =
              integral (:real^1) (\x. g x * h(drop x)))
     ==> negligible {x | ~(f x = g x)}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `\x. (f:real^1->complex) x - g x` L2_SCHWARTZ_UNIQUE) THEN
  REWRITE_TAC[COMPLEX_SUB_0] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[LSPACE_SUB; REAL_POS] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[COMPLEX_SUB_RDISTRIB] THEN
  ASM_SIMP_TAC[INTEGRAL_SUB; L2_SCHWARTZ_PRODUCT_INTEGRABLE;
               COMPLEX_SUB_REFL]);;

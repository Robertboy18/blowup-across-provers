(* ========================================================================= *)
(* Real Hilbert principal values (PDEAtlas                                   *)
(* PDE/Analysis/Fourier/HilbertTransform/PrincipalValue.lean).               *)
(* ========================================================================= *)

needs "Multivariate/realanalysis.ml";;

(* PDE.Analysis.hilbertTruncation f x e =                                    *)
(*   pi^-1 * integral over {t | e < |t|} of f(x - t) / t.                    *)
let hilbert_truncation = new_definition
 `hilbert_truncation (f:real->real) (x:real) (e:real) =
    inv pi * lean_integral {t | e < abs t} (\t. f(x - t) / t)`;;

(* PDE.Analysis.HasHilbertPV f x h: the tails are integrable and the         *)
(* truncations tend to h as e -> 0+.                                          *)
let has_hilbert_pv = new_definition
 `has_hilbert_pv (f:real->real) (x:real) (h:real) <=>
    (!e. &0 < e
         ==> (\t. f(x - t) / t) absolutely_real_integrable_on {t | e < abs t}) /\
    ((hilbert_truncation f x) ---> h) (atreal (&0) within {e | &0 < e})`;;

(* ------------------------------------------------------------------------- *)
(* Linearity of the Bochner integral in a constant factor.                   *)
(* ------------------------------------------------------------------------- *)

let LEAN_INTEGRAL_LMUL = prove
 (`!s f c. lean_integral s (\x. c * f x) = c * lean_integral s f`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `c = &0` THENL
   [ASM_REWRITE_TAC[REAL_MUL_LZERO; lean_integral; ABSOLUTELY_REAL_INTEGRABLE_0;
                    REAL_INTEGRAL_0];
    ALL_TAC] THEN
  REWRITE_TAC[lean_integral] THEN
  SUBGOAL_THEN `(\x. c * f x) absolutely_real_integrable_on s <=>
                f absolutely_real_integrable_on s`
  SUBST1_TAC THENL
   [EQ_TAC THENL
     [DISCH_THEN(MP_TAC o SPEC `inv c:real` o
                 MATCH_MP ABSOLUTELY_REAL_INTEGRABLE_LMUL) THEN
      ASM_SIMP_TAC[REAL_MUL_ASSOC; REAL_MUL_LINV; REAL_MUL_LID; ETA_AX];
      MATCH_ACCEPT_TAC ABSOLUTELY_REAL_INTEGRABLE_LMUL];
    ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[REAL_MUL_RZERO] THEN
  MATCH_MP_TAC REAL_INTEGRAL_LMUL THEN
  ASM_SIMP_TAC[ABSOLUTELY_REAL_INTEGRABLE_IMP_INTEGRABLE]);;

(* ------------------------------------------------------------------------- *)
(* hilbertTruncation_const_mul, HasHilbertPV.const_mul.                      *)
(* ------------------------------------------------------------------------- *)

let HILBERT_TRUNCATION_CONST_MUL = prove
 (`!f c x e. hilbert_truncation (\y. c * f y) x e =
             c * hilbert_truncation f x e`,
  REWRITE_TAC[hilbert_truncation; real_div; GSYM REAL_MUL_ASSOC] THEN
  REWRITE_TAC[LEAN_INTEGRAL_LMUL] THEN REAL_ARITH_TAC);;

let HAS_HILBERT_PV_CONST_MUL = prove
 (`!f x h c. has_hilbert_pv f x h ==> has_hilbert_pv (\y. c * f y) x (c * h)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[has_hilbert_pv] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `c:real` o
               MATCH_MP ABSOLUTELY_REAL_INTEGRABLE_LMUL) THEN
    REWRITE_TAC[real_div; REAL_MUL_ASSOC];
    SUBGOAL_THEN `hilbert_truncation (\y. c * f y) x =
                  (\e. c * hilbert_truncation f x e)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; HILBERT_TRUNCATION_CONST_MUL];
      MATCH_MP_TAC REALLIM_LMUL THEN ASM_REWRITE_TAC[ETA_AX]]]);;

(* ------------------------------------------------------------------------- *)
(* hilbertTruncation_translate, HasHilbertPV.translate.                      *)
(* ------------------------------------------------------------------------- *)

let HILBERT_TRUNCATION_TRANSLATE = prove
 (`!f a x e. hilbert_truncation (\y. f(y + a)) x e =
             hilbert_truncation f (x + a) e`,
  REWRITE_TAC[hilbert_truncation; REAL_ARITH `(x - t) + a = (x + a) - t`]);;

let HAS_HILBERT_PV_TRANSLATE = prove
 (`!f a x h. has_hilbert_pv f (x + a) h ==> has_hilbert_pv (\y. f(y + a)) x h`,
  REPEAT GEN_TAC THEN REWRITE_TAC[has_hilbert_pv] THEN
  SUBGOAL_THEN `hilbert_truncation (\y. f(y + a)) x =
                hilbert_truncation f (x + a)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; HILBERT_TRUNCATION_TRANSLATE];
    REWRITE_TAC[REAL_ARITH `(x - t) + a = (x + a) - t`]]);;

let HAS_HILBERT_PV_TRANSLATE_SUB = prove
 (`!f a x h. has_hilbert_pv f (x - a) h ==> has_hilbert_pv (\y. f(y - a)) x h`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real->real`; `--a:real`; `x:real`; `h:real`]
    HAS_HILBERT_PV_TRANSLATE) THEN
  ASM_REWRITE_TAC[GSYM real_sub]);;

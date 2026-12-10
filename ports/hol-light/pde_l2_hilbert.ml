(* ========================================================================= *)
(* The L^2 Fourier transform and the Hilbert transform: the defining        *)
(* properties of l2_fourier and l2_fourier_inv, congruence under a.e.        *)
(* equality, the Hilbert symbol, and a criterion for Hilbert pairs through   *)
(* an explicit integrable Fourier transform.                                 *)
(* ========================================================================= *)

needs "Autoformalization/fourier_transform.ml";;

prioritize_real();;

(* ------------------------------------------------------------------------- *)
(* The select terms: any L^2 function with the defining property is a.e.     *)
(* equal to l2_fourier f (resp. l2_fourier_inv g), which then has it too.    *)
(* ------------------------------------------------------------------------- *)

let L2_FOURIER_UNIQUE = prove
 (`!f g:real^1->complex.
     g IN complex_l2 /\
     (!h. schwartz h
          ==> integral (:real^1) (\x. g x * h(drop x)) =
              integral (:real^1) (\x. f x * fourier_integral h (drop x)))
     ==> l2_fourier f IN complex_l2 /\
         (!h. schwartz h
              ==> integral (:real^1) (\x. l2_fourier f x * h(drop x)) =
                  integral (:real^1)
                    (\x. f x * fourier_integral h (drop x))) /\
         negligible {x | ~(l2_fourier f x = g x)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(p /\ q) /\ (p /\ q ==> r) ==> p /\ q /\ r`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[l2_fourier] THEN CONV_TAC SELECT_CONV THEN
    EXISTS_TAC `g:real^1->complex` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM ACCEPT_TAC;
    STRIP_TAC THEN MATCH_MP_TAC L2_SCHWARTZ_UNIQUE_EQ THEN
    RULE_ASSUM_TAC(REWRITE_RULE[complex_l2]) THEN REWRITE_TAC[ETA_AX] THEN
    ASM_SIMP_TAC[]]);;

let L2_FOURIER_INV_UNIQUE = prove
 (`!g f:real^1->complex.
     f IN complex_l2 /\
     (!h. schwartz h
          ==> integral (:real^1) (\x. f x * h(drop x)) =
              integral (:real^1) (\x. g x * fourier_integral_inv h (drop x)))
     ==> l2_fourier_inv g IN complex_l2 /\
         (!h. schwartz h
              ==> integral (:real^1) (\x. l2_fourier_inv g x * h(drop x)) =
                  integral (:real^1)
                    (\x. g x * fourier_integral_inv h (drop x))) /\
         negligible {x | ~(l2_fourier_inv g x = f x)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(p /\ q) /\ (p /\ q ==> r) ==> p /\ q /\ r`) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[l2_fourier_inv] THEN CONV_TAC SELECT_CONV THEN
    EXISTS_TAC `f:real^1->complex` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM ACCEPT_TAC;
    STRIP_TAC THEN MATCH_MP_TAC L2_SCHWARTZ_UNIQUE_EQ THEN
    RULE_ASSUM_TAC(REWRITE_RULE[complex_l2]) THEN REWRITE_TAC[ETA_AX] THEN
    ASM_SIMP_TAC[]]);;

let L2_FOURIER_CONG = prove
 (`!f1 f2:real^1->complex.
     negligible {x | ~(f1 x = f2 x)} ==> l2_fourier f1 = l2_fourier f2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[l2_fourier] THEN
  SUBGOAL_THEN
   `!h. integral (:real^1) (\x. f1 x * fourier_integral h (drop x)) =
        integral (:real^1) (\x. f2 x * fourier_integral h (drop x))`
   (fun th -> REWRITE_TAC[th]) THEN
  GEN_TAC THEN MATCH_MP_TAC INTEGRAL_SPIKE THEN
  EXISTS_TAC `{x | ~((f1:real^1->complex) x = f2 x)}` THEN
  ASM_SIMP_TAC[IN_DIFF; IN_ELIM_THM]);;

let L2_FOURIER_INV_CONG = prove
 (`!g1 g2:real^1->complex.
     negligible {x | ~(g1 x = g2 x)}
     ==> l2_fourier_inv g1 = l2_fourier_inv g2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[l2_fourier_inv] THEN
  SUBGOAL_THEN
   `!h. integral (:real^1) (\x. g1 x * fourier_integral_inv h (drop x)) =
        integral (:real^1) (\x. g2 x * fourier_integral_inv h (drop x))`
   (fun th -> REWRITE_TAC[th]) THEN
  GEN_TAC THEN MATCH_MP_TAC INTEGRAL_SPIKE THEN
  EXISTS_TAC `{x | ~((g1:real^1->complex) x = g2 x)}` THEN
  ASM_SIMP_TAC[IN_DIFF; IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* The Hilbert symbol -i sgn xi.                                             *)
(* ------------------------------------------------------------------------- *)

let MEASURABLE_HILBERT_SYMBOL = prove
 (`(\x. hilbert_symbol(drop x)) measurable_on (:real^1)`,
  REWRITE_TAC[hilbert_symbol] THEN
  MATCH_MP_TAC MEASURABLE_ON_CASES THEN
  REWRITE_TAC[MEASURABLE_ON_CONST] THEN CONJ_TAC THENL
   [MATCH_MP_TAC LEBESGUE_MEASURABLE_OPEN THEN
    REWRITE_TAC[drop; OPEN_HALFSPACE_COMPONENT_LT];
    MATCH_MP_TAC MEASURABLE_ON_CASES THEN
    REWRITE_TAC[MEASURABLE_ON_CONST] THEN
    MATCH_MP_TAC LEBESGUE_MEASURABLE_OPEN THEN
    REWRITE_TAC[drop; GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT]]);;

let NORM_HILBERT_SYMBOL_LE_1 = prove
 (`!xi. norm(hilbert_symbol xi) <= &1`,
  GEN_TAC THEN REWRITE_TAC[hilbert_symbol] THEN
  REPEAT COND_CASES_TAC THEN
  REWRITE_TAC[NORM_NEG; COMPLEX_NORM_II; COMPLEX_NORM_CX] THEN
  REAL_ARITH_TAC);;

let HILBERT_SYMBOL_MUL_ABSINT = prove
 (`!k:real->complex.
     (\z. k(drop z)) absolutely_integrable_on (:real^1)
     ==> (\z. hilbert_symbol(drop z) * k(drop z))
         absolutely_integrable_on (:real^1)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_ABSOLUTELY_INTEGRABLE THEN
  EXISTS_TAC `\z:real^1. lift(norm(k(drop z):complex))` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MEASURABLE_ON_COMPLEX_MUL THEN
    REWRITE_TAC[MEASURABLE_HILBERT_SYMBOL] THEN
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[ABSOLUTELY_INTEGRABLE_MEASURABLE]) THEN
    SIMP_TAC[];
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_NORM THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_UNIV; LIFT_DROP; COMPLEX_NORM_MUL] THEN
    X_GEN_TAC `z:real^1` THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    REWRITE_TAC[NORM_POS_LE; NORM_HILBERT_SYMBOL_LE_1]]);;

(* A measurable function with |f x|^2 <= C / (1 + x^2) is in L^2. *)

let L2_DOMINATED = prove
 (`!f:real^1->complex C.
     f measurable_on (:real^1) /\
     (!x. norm(f x) pow 2 <= C * inv(&1 + drop x pow 2))
     ==> f IN complex_l2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[complex_l2; lspace; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_INTEGRABLE THEN
  EXISTS_TAC `\z:real^1. lift((&2 * C / &2) * inv(&1 + drop z pow 2))` THEN
  REWRITE_TAC[DOMINATOR_SQ_INTEGRABLE] THEN CONJ_TAC THENL
   [MATCH_MP_TAC MEASURABLE_ON_LIFT_RPOW THEN
    ASM_SIMP_TAC[MEASURABLE_ON_NORM] THEN REAL_ARITH_TAC;
    REWRITE_TAC[IN_UNIV; LIFT_DROP; NORM_LIFT; RPOW_POW] THEN
    REWRITE_TAC[REAL_ABS_POW; REAL_ABS_NORM] THEN
    ASM_REWRITE_TAC[REAL_ARITH `&2 * C / &2 = C`]]);;

(* ------------------------------------------------------------------------- *)
(* Hilbert pairs from an integrable Fourier transform k: if w and v are the  *)
(* inverse Fourier integrals of k and of hilbert_symbol * k, and all of them *)
(* are in L^2, then (w,v) is a Hilbert pair.                                 *)
(* ------------------------------------------------------------------------- *)

let SCHWARTZ_FOURIER_INTEGRAL_ABSINT = prove
 (`!h. schwartz h
       ==> (\z. fourier_integral h (drop z)) absolutely_integrable_on
           (:real^1)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SCHWARTZ_ABSINT THEN
  REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[SCHWARTZ_FOURIER_INTEGRAL]);;

let SCHWARTZ_FOURIER_INTEGRAL_INV_ABSINT = prove
 (`!h. schwartz h
       ==> (\z. fourier_integral_inv h (drop z)) absolutely_integrable_on
           (:real^1)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SCHWARTZ_ABSINT THEN
  REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[SCHWARTZ_FOURIER_INTEGRAL_INV]);;

let IS_HILBERT_PAIR_DIRECT = prove
 (`!w v (k:real->complex).
     (\z. k(drop z)) absolutely_integrable_on (:real^1) /\
     (\z. k(drop z)) IN complex_l2 /\
     (\x. Cx(w(drop x))) IN complex_l2 /\
     (\x. Cx(v(drop x))) IN complex_l2 /\
     (!x. Cx(w x) = fourier_integral_inv k x) /\
     (!x. Cx(v x) =
          fourier_integral_inv (\xi. hilbert_symbol xi * k xi) x)
     ==> is_hilbert_pair w v`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[is_hilbert_pair] THEN
  EXISTS_TAC `\x. Cx(w(drop x))` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[EMPTY_GSPEC; NEGLIGIBLE_EMPTY] THEN
  SUBGOAL_THEN
   `negligible {x | ~(l2_fourier (\x. Cx(w(drop x))) x = k(drop x))}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\x. Cx(w(drop x))`;
                   `\x:real^1. (k:real->complex)(drop x)`]
      L2_FOURIER_UNIQUE) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `h:real->complex` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`k:real->complex`; `fourier_integral h`]
      FOURIER_INTEGRAL_INV_MULTIPLICATION) THEN
    ASM_SIMP_TAC[SCHWARTZ_ABSINT; SCHWARTZ_FOURIER_INTEGRAL_ABSINT;
                 FOURIER_INTEGRAL_INVERSION];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `negligible {x | ~(l2_fourier_inv
                        (\x. hilbert_symbol(drop x) * k(drop x)) x =
                      Cx(v(drop x)))}`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`\x:real^1. hilbert_symbol(drop x) * (k:real->complex)(drop x)`;
      `\x. Cx(v(drop x))`] L2_FOURIER_INV_UNIQUE) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    X_GEN_TAC `h:real->complex` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`\xi. hilbert_symbol xi * (k:real->complex) xi`;
                   `h:real->complex`]
      FOURIER_INTEGRAL_INV_MULTIPLICATION) THEN
    ASM_SIMP_TAC[SCHWARTZ_ABSINT; HILBERT_SYMBOL_MUL_ABSINT] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  REWRITE_TAC[hilbert_transform] THEN
  SUBGOAL_THEN
   `l2_fourier_inv (hilbert_multiplier (l2_fourier (\x. Cx(w(drop x))))) =
    l2_fourier_inv (\x. hilbert_symbol(drop x) * k(drop x))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC L2_FOURIER_INV_CONG THEN
    MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN
    EXISTS_TAC `{x | ~(l2_fourier (\x. Cx(w(drop x))) x = k(drop x))}` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; hilbert_multiplier] THEN MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN
  EXISTS_TAC
   `{x | ~(l2_fourier_inv (\x. hilbert_symbol(drop x) * k(drop x)) x =
           Cx(v(drop x)))}` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]);;

(* ========================================================================= *)
(* Integrals of real and complex functions on R with respect to lborel       *)
(* (Lebesgue measure on the Borel sets): integrability, linearity,           *)
(* monotonicity, a.e. congruence, and measurability of complex functions.    *)
(* A complex function is measurable when its real and imaginary parts are.   *)
(* ========================================================================= *)

open HolKernel Parse boolLib bossLib;
open realTheory realLib transcTheory complexTheory seqTheory pred_setTheory
     extrealTheory measureTheory borelTheory real_borelTheory lebesgueTheory
     martingaleTheory lebesgue_measureTheory sigma_algebraTheory combinTheory
     PDEFourierL2Theory;

val _ = new_theory "PDEComplexInt";

Definition rintegrable_def:
  rintegrable (f : real -> real) <=> integrable lborel (Normal o f)
End

Definition cmeasurable_def:
  cmeasurable a (f : 'a -> complex) <=>
    (\x. RE (f x)) IN borel_measurable a /\ (\x. IM (f x)) IN borel_measurable a
End

Theorem measurable_space_lborel:
  measurable_space lborel = borel
Proof
  rw[lborel_def]
QED

Theorem normal_measurable:
  !a f. sigma_algebra a /\ f IN borel_measurable a ==>
        Normal o f IN Borel_measurable a
Proof
  metis_tac[IN_MEASURABLE_BOREL_IMP_BOREL']
QED

Theorem rintegrable_measurable:
  !f. rintegrable f ==> f IN borel_measurable borel
Proof
  rw[rintegrable_def, integrable_def, measurable_space_lborel] >>
  `real o (Normal o f) IN borel_measurable borel`
    by (MATCH_MP_TAC in_borel_measurable_from_Borel >> rw[sigma_algebra_borel]) >>
  `real o (Normal o f) = f` by rw[FUN_EQ_THM, o_DEF, real_normal] >>
  fs[]
QED

Theorem rintegrable_bound:
  !f g. f IN borel_measurable borel /\ rintegrable g /\ (!x. abs (f x) <= g x) ==>
        rintegrable f
Proof
  rw[rintegrable_def] >>
  MATCH_MP_TAC integrable_bounded >> qexists_tac `Normal o g` >>
  rw[measure_space_lborel, measurable_space_lborel, extreal_abs_def, extreal_le_eq] >>
  MATCH_MP_TAC normal_measurable >> rw[sigma_algebra_borel]
QED

Theorem rint_normal:
  !f. rintegrable f ==> integral lborel (Normal o f) = Normal (rint f)
Proof
  rw[rintegrable_def, rint_def] >>
  `?a. integral lborel (Normal o f) = Normal a`
    by metis_tac[integrable_normal_integral, measure_space_lborel] >>
  rw[real_normal]
QED

Theorem rint_eq:
  !f r. integral lborel (Normal o f) = Normal r ==> rint f = r
Proof
  rw[rint_def, real_normal]
QED

Theorem rint_add:
  !f g. rintegrable f /\ rintegrable g ==>
        rintegrable (\x. f x + g x) /\ rint (\x. f x + g x) = rint f + rint g
Proof
  rpt gen_tac >> strip_tac >>
  `Normal o (\x. f x + g x) = (\x. (Normal o f) x + (Normal o g) x)`
    by rw[FUN_EQ_THM, extreal_add_def] >>
  `integrable lborel (\x. (Normal o f) x + (Normal o g) x)`
    by (MATCH_MP_TAC integrable_add >>
        fs[rintegrable_def, measure_space_lborel, extreal_not_infty]) >>
  `integral lborel (\x. (Normal o f) x + (Normal o g) x) =
   integral lborel (Normal o f) + integral lborel (Normal o g)`
    by (MATCH_MP_TAC integral_add >>
        fs[rintegrable_def, measure_space_lborel, extreal_not_infty]) >>
  `integral lborel (Normal o f) = Normal (rint f) /\
   integral lborel (Normal o g) = Normal (rint g)` by metis_tac[rint_normal] >>
  conj_tac >- (REWRITE_TAC[rintegrable_def] >> ASM_REWRITE_TAC[]) >>
  MATCH_MP_TAC rint_eq >> ASM_REWRITE_TAC[extreal_add_def]
QED

Theorem rint_cmul:
  !f c. rintegrable f ==>
        rintegrable (\x. c * f x) /\ rint (\x. c * f x) = c * rint f
Proof
  rpt gen_tac >> strip_tac >>
  `Normal o (\x. c * f x) = (\x. Normal c * (Normal o f) x)`
    by rw[FUN_EQ_THM, extreal_mul_def] >>
  `integrable lborel (\x. Normal c * (Normal o f) x)`
    by (MATCH_MP_TAC integrable_cmul >> fs[rintegrable_def, measure_space_lborel]) >>
  `integral lborel (\x. Normal c * (Normal o f) x) =
   Normal c * integral lborel (Normal o f)`
    by (MATCH_MP_TAC integral_cmul >> fs[rintegrable_def, measure_space_lborel]) >>
  `integral lborel (Normal o f) = Normal (rint f)` by metis_tac[rint_normal] >>
  conj_tac >- (REWRITE_TAC[rintegrable_def] >> ASM_REWRITE_TAC[]) >>
  MATCH_MP_TAC rint_eq >> ASM_REWRITE_TAC[extreal_mul_def]
QED

Theorem rint_neg:
  !f. rintegrable f ==> rintegrable (\x. -f x) /\ rint (\x. -f x) = -rint f
Proof
  rpt gen_tac >> strip_tac >>
  `(\x. -f x) = (\x. -1 * f x)` by rw[FUN_EQ_THM] >>
  metis_tac[rint_cmul, REAL_MUL_LNEG, REAL_MUL_LID]
QED

Theorem rint_sub:
  !f g. rintegrable f /\ rintegrable g ==>
        rintegrable (\x. f x - g x) /\ rint (\x. f x - g x) = rint f - rint g
Proof
  rpt gen_tac >> strip_tac >>
  `rintegrable (\x. -g x) /\ rint (\x. -g x) = -rint g` by metis_tac[rint_neg] >>
  `(\x. f x - g x) = (\x. f x + (\x. -g x) x)` by rw[FUN_EQ_THM, real_sub] >>
  pop_assum SUBST1_TAC >>
  `rint f - rint g = rint f + rint (\x. -g x)`
    by (pop_assum SUBST1_TAC >> REWRITE_TAC[real_sub]) >>
  pop_assum SUBST1_TAC >>
  MATCH_MP_TAC rint_add >> ASM_REWRITE_TAC[]
QED

Theorem rint_mono:
  !f g. rintegrable f /\ rintegrable g /\ (!x. f x <= g x) ==> rint f <= rint g
Proof
  rpt strip_tac >>
  `integral lborel (Normal o f) <= integral lborel (Normal o g)`
    by (MATCH_MP_TAC integral_mono >> fs[rintegrable_def, measure_space_lborel, extreal_le_eq]) >>
  metis_tac[rint_normal, extreal_le_eq]
QED

Theorem rint_cong_AE:
  !f g. (AE x::lborel. f x = g x) ==> rint f = rint g
Proof
  rw[rint_def] >> AP_TERM_TAC >> MATCH_MP_TAC integral_cong_AE >>
  fs[measure_space_lborel] >>
  MATCH_MP_TAC AE_subset >> qexists_tac `\x. f x = g x` >> rw[]
QED

Theorem rint_nonneg:
  !f. (!x. 0 <= f x) ==> 0 <= rint f
Proof
  rw[rint_def] >>
  `integral lborel (Normal o f) = pos_fn_integral lborel (Normal o f)`
    by (MATCH_MP_TAC integral_pos_fn >> rw[measure_space_lborel, extreal_of_num_def, extreal_le_eq]) >>
  `0 <= pos_fn_integral lborel (Normal o f)`
    by (MATCH_MP_TAC pos_fn_integral_pos >> rw[measure_space_lborel, extreal_of_num_def, extreal_le_eq]) >>
  Cases_on `pos_fn_integral lborel (Normal o f)` >> fs[real_def, extreal_of_num_def, extreal_le_eq]
QED

Theorem rint_pos_fn:
  !f. rintegrable f /\ (!x. 0 <= f x) ==>
      pos_fn_integral lborel (Normal o f) = Normal (rint f)
Proof
  rpt strip_tac >>
  `integral lborel (Normal o f) = pos_fn_integral lborel (Normal o f)`
    by (MATCH_MP_TAC integral_pos_fn >> rw[measure_space_lborel, extreal_of_num_def, extreal_le_eq]) >>
  metis_tac[rint_normal]
QED

Theorem rintegrable_pos:
  !f. f IN borel_measurable borel /\ (!x. 0 <= f x) /\
      pos_fn_integral lborel (Normal o f) <> PosInf ==> rintegrable f
Proof
  rw[rintegrable_def] >>
  `integrable lborel (Normal o f) <=>
   Normal o f IN Borel_measurable (measurable_space lborel) /\
   pos_fn_integral lborel (Normal o f) <> PosInf`
    by (MATCH_MP_TAC integrable_pos >> rw[measure_space_lborel, extreal_of_num_def, extreal_le_eq]) >>
  rw[measurable_space_lborel] >> MATCH_MP_TAC normal_measurable >> rw[sigma_algebra_borel]
QED

Theorem abs_le_of_le_neg_le[local]:
  !a b:real. a <= b /\ -a <= b ==> abs a <= b
Proof
  rw[ABS_BOUNDS] >> REAL_ASM_ARITH_TAC
QED

Theorem rint_abs:
  !f. rintegrable f ==>
      rintegrable (\x. abs (f x)) /\ abs (rint f) <= rint (\x. abs (f x))
Proof
  rpt gen_tac >> strip_tac >>
  `rintegrable (\x. abs (f x))`
    by (fs[rintegrable_def] >>
        `Normal o (\x. abs (f x)) = abs o (Normal o f)`
          by rw[FUN_EQ_THM, extreal_abs_def] >>
        pop_assum SUBST1_TAC >> MATCH_MP_TAC integrable_abs >>
        rw[measure_space_lborel]) >>
  ASM_REWRITE_TAC[] >>
  `rintegrable (\x. -f x) /\ rint (\x. -f x) = -rint f` by metis_tac[rint_neg] >>
  MATCH_MP_TAC abs_le_of_le_neg_le >> conj_tac
  >- (MATCH_MP_TAC rint_mono >> ASM_REWRITE_TAC[] >> BETA_TAC >>
      REWRITE_TAC[ABS_LE]) >>
  qpat_x_assum `rint (\x. -f x) = _` (SUBST1_TAC o SYM) >>
  MATCH_MP_TAC rint_mono >> ASM_REWRITE_TAC[] >> BETA_TAC >>
  GEN_TAC >> ONCE_REWRITE_TAC[GSYM ABS_NEG] >> REWRITE_TAC[ABS_LE]
QED

Theorem rint_zero:
  rint (\x. 0) = 0
Proof
  REWRITE_TAC[rint_def] >>
  `Normal o (\x:real. 0) = (\x. 0)` by rw[FUN_EQ_THM, extreal_of_num_def] >>
  ASM_REWRITE_TAC[] >>
  `integral lborel (\x. 0) = 0`
    by (MATCH_MP_TAC integral_zero >> REWRITE_TAC[measure_space_lborel]) >>
  ASM_REWRITE_TAC[] >> REWRITE_TAC[extreal_of_num_def, real_normal]
QED

(* ---- complex components ---- *)

Theorem RE_ADD:
  !z w. RE (z + w) = RE z + RE w
Proof
  rw[complex_add, RE]
QED

Theorem IM_ADD:
  !z w. IM (z + w) = IM z + IM w
Proof
  rw[complex_add, IM]
QED

Theorem RE_NEG:
  !z. RE (-z) = -RE z
Proof
  rw[complex_neg, RE]
QED

Theorem IM_NEG:
  !z. IM (-z) = -IM z
Proof
  rw[complex_neg, IM]
QED

Theorem RE_SUB:
  !z w. RE (z - w) = RE z - RE w
Proof
  REWRITE_TAC[complex_sub, RE_ADD, RE_NEG, real_sub]
QED

Theorem IM_SUB:
  !z w. IM (z - w) = IM z - IM w
Proof
  REWRITE_TAC[complex_sub, IM_ADD, IM_NEG, real_sub]
QED

Theorem RE_MUL:
  !z w. RE (z * w) = RE z * RE w - IM z * IM w
Proof
  REWRITE_TAC[complex_mul] >> REWRITE_TAC[RE]
QED

Theorem IM_MUL:
  !z w. IM (z * w) = RE z * IM w + IM z * RE w
Proof
  REWRITE_TAC[complex_mul] >> REWRITE_TAC[IM]
QED

Theorem RE_CONJ:
  !z. RE (conj z) = RE z
Proof
  REWRITE_TAC[conj] >> REWRITE_TAC[RE]
QED

Theorem IM_CONJ:
  !z. IM (conj z) = -IM z
Proof
  REWRITE_TAC[conj] >> REWRITE_TAC[IM]
QED

Theorem RE_PAIR:
  !a b. RE (a, b) = a
Proof
  rw[RE]
QED

Theorem IM_PAIR:
  !a b. IM (a, b) = b
Proof
  rw[IM]
QED

Theorem RE_I:
  RE i = 0
Proof
  rw[i, RE]
QED

Theorem IM_I:
  IM i = 1
Proof
  rw[i, IM]
QED

Theorem RE_SCALAR:
  !(k:real) (z:complex). RE (k * z) = k * RE z
Proof
  REWRITE_TAC[complex_scalar_lmul] >> REWRITE_TAC[RE]
QED

Theorem IM_SCALAR:
  !(k:real) (z:complex). IM (k * z) = k * IM z
Proof
  REWRITE_TAC[complex_scalar_lmul] >> REWRITE_TAC[IM]
QED

Theorem exp_i_of_real:
  !t. exp (i * complex_of_real t) = (cos t, sin t)
Proof
  rw[complex_exp, complex_mul, i, complex_of_real, RE, IM, EXP_0,
     complex_scalar_lmul]
QED

Theorem RE_EXP_I:
  !t. RE (exp (i * complex_of_real t)) = cos t
Proof
  REWRITE_TAC[exp_i_of_real, RE_PAIR]
QED

Theorem IM_EXP_I:
  !t. IM (exp (i * complex_of_real t)) = sin t
Proof
  REWRITE_TAC[exp_i_of_real, IM_PAIR]
QED

Theorem modu_exp_i:
  !t. modu (exp (i * complex_of_real t)) = 1
Proof
  REWRITE_TAC[exp_i_of_real, MODU_UNIT]
QED

Theorem sq_add_le_abs_sq[local]:
  !x y:real. x pow 2 + y pow 2 <= (abs x + abs y) pow 2
Proof
  rpt gen_tac >>
  `0 <= abs x * abs y` by (MATCH_MP_TAC REAL_LE_MUL >> REWRITE_TAC[ABS_POS]) >>
  `abs x pow 2 + abs y pow 2 <= (abs x + abs y) pow 2`
     by (pop_assum mp_tac >> REAL_ARITH_TAC) >>
  fs[REAL_POW2_ABS]
QED

Theorem modu_le_abs_re_im:
  !z. modu z <= abs (RE z) + abs (IM z)
Proof
  gen_tac >> REWRITE_TAC[modu] >>
  `0 <= abs (RE z) + abs (IM z)`
    by (MATCH_MP_TAC REAL_LE_ADD >> REWRITE_TAC[ABS_POS]) >>
  `sqrt ((abs (RE z) + abs (IM z)) pow 2) = abs (RE z) + abs (IM z)`
    by (MATCH_MP_TAC POW_2_SQRT >> ASM_REWRITE_TAC[]) >>
  pop_assum (fn th => CONV_TAC (RAND_CONV (REWR_CONV (SYM th)))) >>
  MATCH_MP_TAC SQRT_MONO_LE >> REWRITE_TAC[sq_add_le_abs_sq] >>
  MATCH_MP_TAC REAL_LE_ADD >> REWRITE_TAC[REAL_LE_POW2]
QED

(* ---- measurability ---- *)

Theorem cborel_cmeasurable:
  !f. cborel f <=> cmeasurable borel f
Proof
  REWRITE_TAC[cborel_def, cmeasurable_def]
QED

Theorem sqrt_le_neg_empty[local]:
  !s (h:'a -> real) c. (!x. 0 <= h x) /\ c < 0 ==>
                       {w | w IN s /\ sqrt (h w) <= c} = {}
Proof
  rw[EXTENSION] >> DISJ2_TAC >> REWRITE_TAC[REAL_NOT_LE] >>
  MATCH_MP_TAC REAL_LTE_TRANS >> qexists_tac `0` >> ASM_REWRITE_TAC[] >>
  MATCH_MP_TAC SQRT_POS_LE >> ASM_REWRITE_TAC[]
QED

Theorem sqrt_le_eq_le_sq[local]:
  !s (h:'a -> real) c. (!x. 0 <= h x) /\ 0 <= c ==>
                       {w | w IN s /\ sqrt (h w) <= c} =
                       {w | w IN s /\ h w <= c pow 2}
Proof
  rw[EXTENSION] >> Cases_on `x IN s` >> ASM_REWRITE_TAC[] >>
  `0 <= h x` by ASM_REWRITE_TAC[] >>
  `0 <= sqrt (h x)` by (MATCH_MP_TAC SQRT_POS_LE >> ASM_REWRITE_TAC[]) >>
  eq_tac >> strip_tac
  >- (`sqrt (h x) pow 2 = h x` by (MATCH_MP_TAC SQRT_POW_2 >> ASM_REWRITE_TAC[]) >>
      pop_assum (SUBST1_TAC o SYM) >> MATCH_MP_TAC POW_LE >> ASM_REWRITE_TAC[])
  >> `sqrt (c pow 2) = c` by (MATCH_MP_TAC POW_2_SQRT >> ASM_REWRITE_TAC[]) >>
  pop_assum (SUBST1_TAC o SYM) >> MATCH_MP_TAC SQRT_MONO_LE >>
  ASM_REWRITE_TAC[]
QED

Theorem in_borel_measurable_sqrt:
  !a h. sigma_algebra a /\ h IN borel_measurable a /\ (!x. 0 <= h x) ==>
        (\x. sqrt (h x)) IN borel_measurable a
Proof
  rpt strip_tac >>
  `!g. g IN borel_measurable a <=>
       g IN (space a -> univ(:real)) /\
       !c. {w | w IN space a /\ g w <= c} IN subsets a`
    by metis_tac[in_borel_measurable_le] >>
  qpat_x_assum `!g. _ <=> _` (fn th => fs[th]) >>
  rw[IN_FUNSET] >>
  Cases_on `c < 0`
  >- (`{w | w IN space a /\ sqrt (h w) <= c} = {}`
        by (MATCH_MP_TAC sqrt_le_neg_empty >> ASM_REWRITE_TAC[]) >>
      ASM_REWRITE_TAC[] >> MATCH_MP_TAC SIGMA_ALGEBRA_EMPTY >>
      ASM_REWRITE_TAC[]) >>
  `0 <= c` by (pop_assum mp_tac >> REAL_ARITH_TAC) >>
  `{w | w IN space a /\ sqrt (h w) <= c} = {w | w IN space a /\ h w <= c pow 2}`
    by (MATCH_MP_TAC sqrt_le_eq_le_sq >> ASM_REWRITE_TAC[]) >>
  ASM_REWRITE_TAC[]
QED

Theorem cmeasurable_modu:
  !a f. sigma_algebra a /\ cmeasurable a f ==>
        (\x. modu (f x)) IN borel_measurable a
Proof
  rw[cmeasurable_def, modu] >>
  HO_MATCH_MP_TAC in_borel_measurable_sqrt >>
  rw[REAL_LE_ADD, REAL_LE_POW2] >>
  MATCH_MP_TAC in_borel_measurable_add >>
  qexistsl_tac [`\x. RE (f x) pow 2`, `\x. IM (f x) pow 2`] >> rw[]
  >- (MATCH_MP_TAC in_borel_measurable_pow2 >>
      qexists_tac `\x. RE (f x)` >> rw[])
  >> MATCH_MP_TAC in_borel_measurable_pow2 >>
  qexists_tac `\x. IM (f x)` >> rw[]
QED

Theorem in_borel_measurable_add2:
  !a p q. sigma_algebra a /\ p IN borel_measurable a /\ q IN borel_measurable a ==>
          (\x. p x + q x) IN borel_measurable a
Proof
  rpt strip_tac >> MATCH_MP_TAC in_borel_measurable_add >>
  qexistsl_tac [`p`, `q`] >> rw[]
QED

Theorem in_borel_measurable_sub2:
  !a p q. sigma_algebra a /\ p IN borel_measurable a /\ q IN borel_measurable a ==>
          (\x. p x - q x) IN borel_measurable a
Proof
  rpt strip_tac >> MATCH_MP_TAC in_borel_measurable_sub >>
  qexistsl_tac [`p`, `q`] >> rw[]
QED

Theorem in_borel_measurable_mul2:
  !a p q. sigma_algebra a /\ p IN borel_measurable a /\ q IN borel_measurable a ==>
          (\x. p x * q x) IN borel_measurable a
Proof
  rpt strip_tac >> MATCH_MP_TAC in_borel_measurable_mul >>
  qexistsl_tac [`p`, `q`] >> rw[]
QED

Theorem cmeasurable_add:
  !a f g. sigma_algebra a /\ cmeasurable a f /\ cmeasurable a g ==>
          cmeasurable a (\x. f x + g x)
Proof
  rw[cmeasurable_def, RE_ADD, IM_ADD] >>
  HO_MATCH_MP_TAC in_borel_measurable_add2 >> rw[]
QED

Theorem cmeasurable_neg:
  !a f. sigma_algebra a /\ cmeasurable a f ==> cmeasurable a (\x. -f x)
Proof
  rw[cmeasurable_def, RE_NEG, IM_NEG] >>
  HO_MATCH_MP_TAC in_borel_measurable_ainv >> rw[]
QED

Theorem cmeasurable_sub:
  !a f g. sigma_algebra a /\ cmeasurable a f /\ cmeasurable a g ==>
          cmeasurable a (\x. f x - g x)
Proof
  rw[cmeasurable_def, RE_SUB, IM_SUB] >>
  HO_MATCH_MP_TAC in_borel_measurable_sub2 >> rw[]
QED

Theorem cmeasurable_mul:
  !a f g. sigma_algebra a /\ cmeasurable a f /\ cmeasurable a g ==>
          cmeasurable a (\x. f x * g x)
Proof
  rw[cmeasurable_def, RE_MUL, IM_MUL]
  >- (HO_MATCH_MP_TAC in_borel_measurable_sub2 >> rw[] >>
      HO_MATCH_MP_TAC in_borel_measurable_mul2 >> rw[])
  >> HO_MATCH_MP_TAC in_borel_measurable_add2 >> rw[] >>
  HO_MATCH_MP_TAC in_borel_measurable_mul2 >> rw[]
QED

Theorem cmeasurable_conj:
  !a f. sigma_algebra a /\ cmeasurable a f ==> cmeasurable a (\x. conj (f x))
Proof
  rw[cmeasurable_def, RE_CONJ, IM_CONJ] >>
  HO_MATCH_MP_TAC in_borel_measurable_ainv >> rw[]
QED

Theorem cmeasurable_const:
  !a c. sigma_algebra a ==> cmeasurable a (\x. c)
Proof
  rw[cmeasurable_def] >> MATCH_MP_TAC in_borel_measurable_const >>
  rw[] >> metis_tac[]
QED

Theorem cmeasurable_of_real:
  !a f. sigma_algebra a /\ f IN borel_measurable a ==>
        cmeasurable a (\x. complex_of_real (f x))
Proof
  rw[cmeasurable_def, RE_COMPLEX_OF_REAL, IM_COMPLEX_OF_REAL]
  >- (`(\x. f x) = f` by rw[FUN_EQ_THM] >> ASM_REWRITE_TAC[])
  >> MATCH_MP_TAC in_borel_measurable_const >> rw[] >> metis_tac[]
QED

Theorem cmeasurable_comp:
  !a b f g. f IN measurable a b /\ cmeasurable b g ==>
            cmeasurable a (\x. g (f x))
Proof
  rpt gen_tac >> REWRITE_TAC[cmeasurable_def] >> BETA_TAC >> strip_tac >>
  `(\x. RE (g (f x))) = (\y. RE (g y)) o f /\
   (\x. IM (g (f x))) = (\y. IM (g y)) o f` by rw[FUN_EQ_THM] >>
  ONCE_ASM_REWRITE_TAC[] >> conj_tac >> MATCH_MP_TAC MEASURABLE_COMP >>
  qexists_tac `b` >> ASM_REWRITE_TAC[]
QED

Theorem cos_borel:
  cos IN borel_measurable borel
Proof
  MATCH_MP_TAC in_borel_measurable_continuous_on >>
  MATCH_MP_TAC real_topologyTheory.CONTINUOUS_AT_IMP_CONTINUOUS_ON >>
  rw[GSYM limTheory.contl_eq_continuous_at] >>
  metis_tac[limTheory.DIFF_CONT, DIFF_COS]
QED

Theorem sin_borel:
  sin IN borel_measurable borel
Proof
  MATCH_MP_TAC in_borel_measurable_continuous_on >>
  MATCH_MP_TAC real_topologyTheory.CONTINUOUS_AT_IMP_CONTINUOUS_ON >>
  rw[GSYM limTheory.contl_eq_continuous_at] >>
  metis_tac[limTheory.DIFF_CONT, DIFF_SIN]
QED

Theorem cmeasurable_exp_i:
  !a t. sigma_algebra a /\ t IN borel_measurable a ==>
        cmeasurable a (\x. exp (i * complex_of_real (t x)))
Proof
  rw[cmeasurable_def, RE_EXP_I, IM_EXP_I] >>
  MATCH_MP_TAC in_measurable_borel_comp_borel
  >- (qexistsl_tac [`cos`, `t`] >> rw[cos_borel])
  >> qexistsl_tac [`sin`, `t`] >> rw[sin_borel]
QED

(* ------------------------------------------------------------------------- *)
(* Integrals of complex functions: components, integrability by components,  *)
(* linearity, conjugation, real functions, a.e. congruence, |cint f| bound.  *)
(* ------------------------------------------------------------------------- *)

Theorem RE_CINT:
  !f. RE (cint f) = rint (\x. RE (f x))
Proof
  REWRITE_TAC[cint_def, RE_PAIR]
QED

Theorem IM_CINT:
  !f. IM (cint f) = rint (\x. IM (f x))
Proof
  REWRITE_TAC[cint_def, IM_PAIR]
QED

Theorem cint_eq:
  !f z. rint (\x. RE (f x)) = RE z /\ rint (\x. IM (f x)) = IM z ==>
        cint f = z
Proof
  rpt strip_tac >> ONCE_REWRITE_TAC[COMPLEX_RE_IM_EQ] >>
  ASM_REWRITE_TAC[RE_CINT, IM_CINT]
QED

Theorem rintegrable_zero:
  rintegrable (\x. 0)
Proof
  REWRITE_TAC[rintegrable_def] >>
  `Normal o (\x:real. 0) = (\x. 0)` by rw[FUN_EQ_THM, extreal_of_num_def] >>
  ASM_REWRITE_TAC[] >> MATCH_MP_TAC integrable_zero >>
  REWRITE_TAC[measure_space_lborel]
QED

Theorem abs_modu[local]:
  !z. abs (modu z) = modu z
Proof
  REWRITE_TAC[REWRITE_RULE [GSYM ABS_REFL] MODU_POS]
QED

Theorem cintegrable_iff:
  !f. cintegrable f <=>
      cborel f /\ rintegrable (\x. RE (f x)) /\ rintegrable (\x. IM (f x))
Proof
  gen_tac >> REWRITE_TAC[cintegrable_def, GSYM rintegrable_def] >>
  EQ_TAC >> strip_tac >> ASM_REWRITE_TAC[] >| [
    RULE_ASSUM_TAC (REWRITE_RULE[cborel_def]) >> conj_tac >>
    MATCH_MP_TAC rintegrable_bound >> qexists_tac `\x. modu (f x)` >>
    ASM_REWRITE_TAC[] >> BETA_TAC >> REWRITE_TAC[RE_IM_LE_MODU],
    `rintegrable (\x. abs (RE (f x))) /\ rintegrable (\x. abs (IM (f x)))`
      by (conj_tac >| [
            MP_TAC (BETA_RULE (Q.SPEC `\x. RE (f x)` rint_abs)),
            MP_TAC (BETA_RULE (Q.SPEC `\x. IM (f x)` rint_abs))] >>
          ASM_REWRITE_TAC[] >> strip_tac >> ASM_REWRITE_TAC[]) >>
    MP_TAC (BETA_RULE (Q.SPECL [`\x. abs (RE (f x))`, `\x. abs (IM (f x))`]
                         rint_add)) >>
    ASM_REWRITE_TAC[] >> strip_tac >>
    MATCH_MP_TAC rintegrable_bound >>
    qexists_tac `\x. abs (RE (f x)) + abs (IM (f x))` >>
    ASM_REWRITE_TAC[] >> conj_tac >| [
      MATCH_MP_TAC cmeasurable_modu >>
      ASM_REWRITE_TAC[sigma_algebra_borel, GSYM cborel_cmeasurable],
      BETA_TAC >> REWRITE_TAC[abs_modu, modu_le_abs_re_im]]]
QED

Theorem cintegrable_modu:
  !f. cintegrable f ==> rintegrable (\x. modu (f x))
Proof
  REWRITE_TAC[cintegrable_def, GSYM rintegrable_def] >> rpt strip_tac
QED

Theorem cintegrable_bound:
  !f g. cborel f /\ rintegrable g /\ (!x. modu (f x) <= g x) ==>
        cintegrable f
Proof
  rpt strip_tac >> REWRITE_TAC[cintegrable_def, GSYM rintegrable_def] >>
  ASM_REWRITE_TAC[] >> MATCH_MP_TAC rintegrable_bound >>
  qexists_tac `g` >> ASM_REWRITE_TAC[abs_modu] >> BETA_TAC >>
  ASM_REWRITE_TAC[abs_modu] >>
  MATCH_MP_TAC cmeasurable_modu >>
  ASM_REWRITE_TAC[sigma_algebra_borel, GSYM cborel_cmeasurable]
QED

Theorem cint_add:
  !f g. cintegrable f /\ cintegrable g ==>
        cintegrable (\x. f x + g x) /\ cint (\x. f x + g x) = cint f + cint g
Proof
  rpt gen_tac >> REWRITE_TAC[cintegrable_iff] >> BETA_TAC >> strip_tac >>
  MP_TAC (BETA_RULE (Q.SPECL [`\x. RE (f x)`, `\x. RE (g x)`] rint_add)) >>
  MP_TAC (BETA_RULE (Q.SPECL [`\x. IM (f x)`, `\x. IM (g x)`] rint_add)) >>
  ASM_REWRITE_TAC[] >> rpt (disch_then strip_assume_tac) >>
  ASM_REWRITE_TAC[RE_ADD, IM_ADD, cborel_cmeasurable] >> conj_tac >| [
    MATCH_MP_TAC cmeasurable_add >>
    ASM_REWRITE_TAC[sigma_algebra_borel, GSYM cborel_cmeasurable],
    MATCH_MP_TAC cint_eq >> BETA_TAC >>
    ASM_REWRITE_TAC[RE_ADD, IM_ADD, RE_CINT, IM_CINT]]
QED

Theorem cint_neg:
  !f. cintegrable f ==>
      cintegrable (\x. -f x) /\ cint (\x. -f x) = -cint f
Proof
  rpt gen_tac >> REWRITE_TAC[cintegrable_iff] >> BETA_TAC >> strip_tac >>
  MP_TAC (BETA_RULE (Q.SPEC `\x. RE (f x)` rint_neg)) >>
  MP_TAC (BETA_RULE (Q.SPEC `\x. IM (f x)` rint_neg)) >>
  ASM_REWRITE_TAC[] >> rpt (disch_then strip_assume_tac) >>
  ASM_REWRITE_TAC[RE_NEG, IM_NEG, cborel_cmeasurable] >> conj_tac >| [
    MATCH_MP_TAC cmeasurable_neg >>
    ASM_REWRITE_TAC[sigma_algebra_borel, GSYM cborel_cmeasurable],
    MATCH_MP_TAC cint_eq >> BETA_TAC >>
    ASM_REWRITE_TAC[RE_NEG, IM_NEG, RE_CINT, IM_CINT]]
QED

Theorem cint_sub:
  !f g. cintegrable f /\ cintegrable g ==>
        cintegrable (\x. f x - g x) /\ cint (\x. f x - g x) = cint f - cint g
Proof
  rpt gen_tac >> REWRITE_TAC[cintegrable_iff] >> BETA_TAC >> strip_tac >>
  MP_TAC (BETA_RULE (Q.SPECL [`\x. RE (f x)`, `\x. RE (g x)`] rint_sub)) >>
  MP_TAC (BETA_RULE (Q.SPECL [`\x. IM (f x)`, `\x. IM (g x)`] rint_sub)) >>
  ASM_REWRITE_TAC[] >> rpt (disch_then strip_assume_tac) >>
  ASM_REWRITE_TAC[RE_SUB, IM_SUB, cborel_cmeasurable] >> conj_tac >| [
    MATCH_MP_TAC cmeasurable_sub >>
    ASM_REWRITE_TAC[sigma_algebra_borel, GSYM cborel_cmeasurable],
    MATCH_MP_TAC cint_eq >> BETA_TAC >>
    ASM_REWRITE_TAC[RE_SUB, IM_SUB, RE_CINT, IM_CINT]]
QED

Theorem cmeasurable_cmul:
  !a (c:complex) f. sigma_algebra a /\ cmeasurable a f ==>
                    cmeasurable a (\x. c * f x)
Proof
  rpt strip_tac >>
  MP_TAC (BETA_RULE (Q.SPECL [`a`, `\x. c`, `f`] cmeasurable_mul)) >>
  ASM_REWRITE_TAC[] >> disch_then MATCH_MP_TAC >>
  MATCH_MP_TAC cmeasurable_const >> ASM_REWRITE_TAC[]
QED

Theorem cint_cmul:
  !f (c:complex). cintegrable f ==>
        cintegrable (\x. c * f x) /\ cint (\x. c * f x) = c * cint f
Proof
  rpt gen_tac >> REWRITE_TAC[cintegrable_iff] >> BETA_TAC >> strip_tac >>
  MP_TAC (BETA_RULE (Q.SPECL [`\x. RE (f x)`, `RE (c:complex)`] rint_cmul)) >>
  MP_TAC (BETA_RULE (Q.SPECL [`\x. IM (f x)`, `IM (c:complex)`] rint_cmul)) >>
  MP_TAC (BETA_RULE (Q.SPECL [`\x. IM (f x)`, `RE (c:complex)`] rint_cmul)) >>
  MP_TAC (BETA_RULE (Q.SPECL [`\x. RE (f x)`, `IM (c:complex)`] rint_cmul)) >>
  ASM_REWRITE_TAC[] >> rpt (disch_then strip_assume_tac) >>
  MP_TAC (BETA_RULE (Q.SPECL [`\x. RE (c:complex) * RE (f x)`,
                              `\x. IM (c:complex) * IM (f x)`] rint_sub)) >>
  MP_TAC (BETA_RULE (Q.SPECL [`\x. RE (c:complex) * IM (f x)`,
                              `\x. IM (c:complex) * RE (f x)`] rint_add)) >>
  ASM_REWRITE_TAC[] >> rpt (disch_then strip_assume_tac) >>
  ASM_REWRITE_TAC[RE_MUL, IM_MUL, cborel_cmeasurable] >> conj_tac >| [
    MATCH_MP_TAC cmeasurable_cmul >>
    ASM_REWRITE_TAC[sigma_algebra_borel, GSYM cborel_cmeasurable],
    MATCH_MP_TAC cint_eq >> BETA_TAC >>
    ASM_REWRITE_TAC[RE_MUL, IM_MUL, RE_CINT, IM_CINT]]
QED

Theorem cint_conj:
  !f. cintegrable f ==>
      cintegrable (\x. conj (f x)) /\ cint (\x. conj (f x)) = conj (cint f)
Proof
  rpt gen_tac >> REWRITE_TAC[cintegrable_iff] >> BETA_TAC >> strip_tac >>
  MP_TAC (BETA_RULE (Q.SPEC `\x. IM (f x)` rint_neg)) >>
  ASM_REWRITE_TAC[] >> rpt (disch_then strip_assume_tac) >>
  ASM_REWRITE_TAC[RE_CONJ, IM_CONJ, cborel_cmeasurable] >> conj_tac >| [
    MATCH_MP_TAC cmeasurable_conj >>
    ASM_REWRITE_TAC[sigma_algebra_borel, GSYM cborel_cmeasurable],
    MATCH_MP_TAC cint_eq >> BETA_TAC >>
    ASM_REWRITE_TAC[RE_CONJ, IM_CONJ, RE_CINT, IM_CINT]]
QED

Theorem cint_of_real:
  !f. cint (\x. complex_of_real (f x)) = complex_of_real (rint f)
Proof
  gen_tac >> MATCH_MP_TAC cint_eq >> BETA_TAC >>
  REWRITE_TAC[RE_COMPLEX_OF_REAL, IM_COMPLEX_OF_REAL, rint_zero, ETA_AX]
QED

Theorem cintegrable_of_real:
  !f. rintegrable f ==> cintegrable (\x. complex_of_real (f x))
Proof
  rpt strip_tac >> REWRITE_TAC[cintegrable_iff] >> BETA_TAC >>
  ASM_REWRITE_TAC[RE_COMPLEX_OF_REAL, IM_COMPLEX_OF_REAL, rintegrable_zero,
                  ETA_AX, cborel_cmeasurable] >>
  MATCH_MP_TAC cmeasurable_of_real >>
  ASM_REWRITE_TAC[sigma_algebra_borel] >>
  MATCH_MP_TAC rintegrable_measurable >> ASM_REWRITE_TAC[]
QED

Theorem cint_cong_AE:
  !f g. (AE x::lborel. f x = g x) ==> cint f = cint g
Proof
  rpt strip_tac >> MATCH_MP_TAC cint_eq >>
  REWRITE_TAC[RE_CINT, IM_CINT] >> conj_tac >>
  MATCH_MP_TAC rint_cong_AE >> BETA_TAC >>
  HO_MATCH_MP_TAC AE_subset >> qexists_tac `\x. f x = g x` >>
  BETA_TAC >> ASM_REWRITE_TAC[] >> rpt strip_tac >> ASM_REWRITE_TAC[]
QED

Theorem cint_cong:
  !f g. (!x. f x = g x) ==> cint f = cint g
Proof
  rpt strip_tac >> `f = g` by ASM_REWRITE_TAC[FUN_EQ_THM] >>
  ASM_REWRITE_TAC[]
QED

Theorem re_le_modu[local]:
  !z. RE z <= modu z
Proof
  gen_tac >> MATCH_MP_TAC REAL_LE_TRANS >> qexists_tac `abs (RE z)` >>
  REWRITE_TAC[ABS_LE, RE_IM_LE_MODU]
QED

Theorem modu_cint_le:
  !f. cintegrable f ==> modu (cint f) <= rint (\x. modu (f x))
Proof
  rpt strip_tac >>
  Cases_on `cint f = 0` >- (
    ASM_REWRITE_TAC[MODU_0] >> MATCH_MP_TAC rint_nonneg >> BETA_TAC >>
    REWRITE_TAC[MODU_POS]) >>
  `0 < modu (cint f)` by ASM_REWRITE_TAC[GSYM MODU_NZ] >>
  `modu (cint f) <> 0` by (pop_assum mp_tac >> REAL_ARITH_TAC) >>
  qabbrev_tac `u = complex_of_real (inv (modu (cint f))) * conj (cint f)` >>
  `modu u = 1`
    by (qunabbrev_tac `u` >>
        REWRITE_TAC[MODU_MUL, MODU_REAL, MODU_CONJ] >>
        `0 < inv (modu (cint f))` by ASM_REWRITE_TAC[REAL_LT_INV_EQ] >>
        `abs (inv (modu (cint f))) = inv (modu (cint f))`
          by (ASM_REWRITE_TAC[ABS_REFL] >> MATCH_MP_TAC REAL_LT_IMP_LE >>
              ASM_REWRITE_TAC[]) >>
        ASM_REWRITE_TAC[] >> MATCH_MP_TAC REAL_MUL_LINV >>
        ASM_REWRITE_TAC[]) >>
  `RE (u * cint f) = modu (cint f)`
    by (qunabbrev_tac `u` >>
        REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC, COMPLEX_MUL_LCONJ1] >>
        REWRITE_TAC[RE_MUL, RE_COMPLEX_OF_REAL, IM_COMPLEX_OF_REAL, REAL_MUL_LZERO,
                    REAL_SUB_RZERO, POW_2, REAL_MUL_ASSOC] >>
        `inv (modu (cint f)) * modu (cint f) = 1`
          by (MATCH_MP_TAC REAL_MUL_LINV >> ASM_REWRITE_TAC[]) >>
        ASM_REWRITE_TAC[REAL_MUL_LID]) >>
  MP_TAC (Q.SPECL [`f`, `u`] cint_cmul) >> ASM_REWRITE_TAC[] >>
  strip_tac >>
  qpat_x_assum `RE (u * cint f) = _` (SUBST1_TAC o SYM) >>
  qpat_x_assum `cint (\x. u * f x) = _` (SUBST1_TAC o SYM) >>
  REWRITE_TAC[RE_CINT] >> MATCH_MP_TAC rint_mono >> BETA_TAC >>
  rpt conj_tac >| [
    qpat_x_assum `cintegrable (\x. u * f x)` mp_tac >>
    REWRITE_TAC[cintegrable_iff] >> BETA_TAC >> strip_tac >>
    ASM_REWRITE_TAC[],
    MATCH_MP_TAC cintegrable_modu >> ASM_REWRITE_TAC[],
    gen_tac >> MATCH_MP_TAC REAL_LE_TRANS >> qexists_tac `modu (u * f x)` >>
    ASM_REWRITE_TAC[re_le_modu, MODU_MUL, REAL_MUL_LID, REAL_LE_REFL]]
QED

val _ = export_theory();

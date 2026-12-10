(* ========================================================================= *)
(* Limit theorems and Fubini for integrals on R with respect to lborel:      *)
(* monotone and dominated convergence for rint, measurability on            *)
(* borel x borel and of sections, Tonelli, measurability of parametric      *)
(* integrals, and Fubini for real and complex functions bounded by a        *)
(* product g1 x * g2 y of integrable functions.                             *)
(* ========================================================================= *)

open HolKernel Parse boolLib bossLib;
open realTheory realLib transcTheory complexTheory seqTheory pred_setTheory
     extrealTheory measureTheory borelTheory real_borelTheory lebesgueTheory
     martingaleTheory lebesgue_measureTheory sigma_algebraTheory combinTheory
     PDEFourierL2Theory PDEComplexIntTheory;

val _ = new_theory "PDEFubini";

(* ------------------------------------------------------------------------- *)
(* Monotone and dominated convergence for rint                               *)
(* ------------------------------------------------------------------------- *)

Theorem rint_mono_sup:
  !f h. (!n x. 0 <= h n x) /\ (!n x. h n x <= h (SUC n) x) /\
        (!n. rintegrable (h n)) /\ (!x. ((\n. h n x) --> f x) sequentially) ==>
        pos_fn_integral lborel (Normal o f) =
        sup (IMAGE (\n. Normal (rint (h n))) UNIV)
Proof
  rpt strip_tac >>
  `!n. pos_fn_integral lborel (Normal o h n) = Normal (rint (h n))`
    by (gen_tac >> MATCH_MP_TAC rint_pos_fn >> ASM_REWRITE_TAC[]) >>
  `(\n. Normal (rint (h n))) = (\n. pos_fn_integral lborel (Normal o h n))`
    by (REWRITE_TAC[FUN_EQ_THM] >> BETA_TAC >> ASM_REWRITE_TAC[]) >>
  pop_assum SUBST1_TAC >>
  MATCH_MP_TAC (BETA_RULE (ISPECL [``lborel``, ``Normal o (f:real->real)``,
                                   ``\n. Normal o (h:num->real->real) n``]
                                  lebesgue_monotone_convergence)) >>
  REWRITE_TAC[measure_space_lborel, m_space_lborel, sets_lborel, SPACE] >>
  rpt conj_tac >| [
    gen_tac >> MATCH_MP_TAC normal_measurable >>
    REWRITE_TAC[sigma_algebra_borel] >> MATCH_MP_TAC rintegrable_measurable >>
    ASM_REWRITE_TAC[],
    rw[extreal_of_num_def, extreal_le_eq],
    rw[ext_mono_increasing_suc, extreal_le_eq] >> fs[],
    rpt strip_tac >> REWRITE_TAC[o_DEF] >> BETA_TAC >>
    `mono_increasing (\n. h n x)`
      by (REWRITE_TAC[mono_increasing_suc] >> BETA_TAC >> ASM_REWRITE_TAC[]) >>
    drule sup_seq' >> disch_then (MP_TAC o Q.SPEC `(f:real->real) (x:real)`) >>
    BETA_TAC >> ASM_REWRITE_TAC[]]
QED

Theorem lim_nonneg[local]:
  !(s : num -> real) l. (!n. 0 <= s n) /\ (s --> l) sequentially ==> 0 <= l
Proof
  rpt strip_tac >> fs[LIM_SEQUENTIALLY_SEQ] >>
  MATCH_MP_TAC SEQ_LE >> qexistsl_tac [`\n. 0`, `s`] >>
  ASM_REWRITE_TAC[SEQ_CONST] >> BETA_TAC >> ASM_REWRITE_TAC[]
QED

Theorem rint_mono_limit_measurable[local]:
  !f h. (!n x. 0 <= h n x) /\ (!n x. h n x <= h (SUC n) x) /\
        (!n. rintegrable (h n)) /\ (!x. ((\n. h n x) --> f x) sequentially) ==>
        f IN borel_measurable borel /\ (!x. 0 <= f x)
Proof
  rpt gen_tac >> strip_tac >>
  `!x. 0 <= f x`
    by (gen_tac >> MATCH_MP_TAC lim_nonneg >> qexists_tac `\n. h n x` >>
        BETA_TAC >> ASM_REWRITE_TAC[]) >>
  ASM_REWRITE_TAC[] >>
  `Normal o f IN Borel_measurable borel`
    by (MATCH_MP_TAC IN_MEASURABLE_BOREL_MONO_SUP >>
        qexists_tac `\n. Normal o h n` >> BETA_TAC >>
        REWRITE_TAC[sigma_algebra_borel] >> rpt conj_tac >| [
          gen_tac >> MATCH_MP_TAC normal_measurable >>
          REWRITE_TAC[sigma_algebra_borel] >>
          MATCH_MP_TAC rintegrable_measurable >> ASM_REWRITE_TAC[],
          rw[extreal_le_eq] >> fs[],
          rpt strip_tac >> REWRITE_TAC[o_DEF] >> BETA_TAC >>
          `mono_increasing (\n. h n x)`
            by (REWRITE_TAC[mono_increasing_suc] >> BETA_TAC >>
                ASM_REWRITE_TAC[]) >>
          drule sup_seq' >> disch_then (MP_TAC o Q.SPEC `(f:real->real) (x:real)`) >>
          BETA_TAC >> ASM_REWRITE_TAC[] >> disch_then (SUBST1_TAC o SYM) >>
          REWRITE_TAC[]]) >>
  `real o (Normal o f) IN borel_measurable borel`
    by (MATCH_MP_TAC in_borel_measurable_from_Borel >>
        ASM_REWRITE_TAC[sigma_algebra_borel]) >>
  `real o (Normal o f) = f` by rw[FUN_EQ_THM, o_DEF, real_normal] >>
  fs[]
QED

Theorem rint_mono_bound:
  !f h C. (!n x. 0 <= h n x) /\ (!n x. h n x <= h (SUC n) x) /\
          (!n. rintegrable (h n)) /\ (!x. ((\n. h n x) --> f x) sequentially) /\
          (!n. rint (h n) <= C) ==>
          rintegrable f /\ rint f <= C
Proof
  rpt gen_tac >> strip_tac >>
  `pos_fn_integral lborel (Normal o f) =
   sup (IMAGE (\n. Normal (rint (h n))) UNIV)`
    by (MATCH_MP_TAC rint_mono_sup >> ASM_REWRITE_TAC[]) >>
  `pos_fn_integral lborel (Normal o f) <= Normal C`
    by (ASM_REWRITE_TAC[] >> REWRITE_TAC[sup_le'] >> rw[] >>
        REWRITE_TAC[extreal_le_eq] >> ASM_REWRITE_TAC[]) >>
  qpat_x_assum `_ = sup _` kall_tac >>
  `f IN borel_measurable borel /\ (!x. 0 <= f x)`
    by (MATCH_MP_TAC rint_mono_limit_measurable >> qexists_tac `h` >>
        ASM_REWRITE_TAC[]) >>
  `rintegrable f`
    by (MATCH_MP_TAC rintegrable_pos >> ASM_REWRITE_TAC[lt_infty] >>
        MATCH_MP_TAC let_trans >> qexists_tac `Normal C` >>
        ASM_REWRITE_TAC[lt_infty]) >>
  ASM_REWRITE_TAC[] >>
  `pos_fn_integral lborel (Normal o f) = Normal (rint f)`
    by (MATCH_MP_TAC rint_pos_fn >> ASM_REWRITE_TAC[]) >>
  fs[extreal_le_eq]
QED

Theorem rint_mono_lim:
  !f h l. (!n x. 0 <= h n x) /\ (!n x. h n x <= h (SUC n) x) /\
          (!n. rintegrable (h n)) /\ (!x. ((\n. h n x) --> f x) sequentially) /\
          ((\n. rint (h n)) --> l) sequentially ==>
          rintegrable f /\ rint f = l
Proof
  rpt gen_tac >> strip_tac >>
  `pos_fn_integral lborel (Normal o f) =
   sup (IMAGE (\n. Normal (rint (h n))) UNIV)`
    by (MATCH_MP_TAC rint_mono_sup >> ASM_REWRITE_TAC[]) >>
  `mono_increasing (\n. rint (h n))`
    by (REWRITE_TAC[mono_increasing_suc] >> BETA_TAC >> gen_tac >>
        MATCH_MP_TAC rint_mono >> ASM_REWRITE_TAC[]) >>
  `sup (IMAGE (\n. Normal (rint (h n))) UNIV) = Normal l`
    by (drule sup_seq' >> disch_then (MP_TAC o Q.SPEC `(l:real)`) >>
        BETA_TAC >> ASM_REWRITE_TAC[]) >>
  `f IN borel_measurable borel /\ (!x. 0 <= f x)`
    by (MATCH_MP_TAC rint_mono_limit_measurable >> qexists_tac `h` >>
        ASM_REWRITE_TAC[]) >>
  `rintegrable f`
    by (MATCH_MP_TAC rintegrable_pos >> fs[extreal_not_infty]) >>
  ASM_REWRITE_TAC[] >>
  `pos_fn_integral lborel (Normal o f) = Normal (rint f)`
    by (MATCH_MP_TAC rint_pos_fn >> ASM_REWRITE_TAC[]) >>
  fs[]
QED

Theorem rint_dominated:
  !f g h. rintegrable g /\ (!n. rintegrable (h n)) /\
          (!n x. abs (h n x) <= g x) /\
          (!x. ((\n. h n x) --> f x) sequentially) ==>
          rintegrable f /\ ((\n. rint (h n)) --> rint f) sequentially
Proof
  rpt gen_tac >> strip_tac >>
  MP_TAC (ISPECL [``lborel``, ``Normal o (f:real->real)``,
                  ``\i. Normal o (h:num->real->real) i``]
                 lebesgue_dominated_convergence) >>
  BETA_TAC >> REWRITE_TAC[measure_space_lborel, o_THM, real_normal,
                          extreal_not_infty] >>
  impl_tac >| [
    rpt conj_tac >| [
      fs[rintegrable_def],
      rpt strip_tac >> ASM_REWRITE_TAC[],
      qexists_tac `Normal o g` >> REWRITE_TAC[o_THM] >> rpt conj_tac >| [
        fs[rintegrable_def],
        gen_tac >> disch_tac >>
        REWRITE_TAC[extreal_of_num_def, extreal_le_eq, extreal_not_infty] >>
        MATCH_MP_TAC REAL_LE_TRANS >> qexists_tac `abs (h 0 x)` >>
        ASM_REWRITE_TAC[ABS_POS],
        rpt strip_tac >> REWRITE_TAC[extreal_abs_def, extreal_le_eq] >>
        ASM_REWRITE_TAC[]]],
    strip_tac >> ASM_REWRITE_TAC[rintegrable_def, rint_def]]
QED

(* ------------------------------------------------------------------------- *)
(* Product measurability, sections, Tonelli and Fubini on lborel x lborel    *)
(* ------------------------------------------------------------------------- *)

Theorem sigma_algebra_borel2:
  sigma_algebra (borel CROSS borel)
Proof
  MATCH_MP_TAC SIGMA_ALGEBRA_PROD_SIGMA_WEAK >> REWRITE_TAC[sigma_algebra_borel]
QED

Theorem lborel_reduce:
  (m_space lborel, measurable_sets lborel) = borel
Proof
  REWRITE_TAC[m_space_lborel, sets_lborel, SPACE]
QED

Theorem sigma_finite_measure_space_lborel:
  sigma_finite_measure_space lborel
Proof
  REWRITE_TAC[sigma_finite_measure_space_def, measure_space_lborel,
              sigma_finite_lborel]
QED

Theorem borel2_FST:
  FST IN borel_measurable (borel CROSS borel)
Proof
  MATCH_MP_TAC MEASURABLE_FST >> REWRITE_TAC[sigma_algebra_borel]
QED

Theorem borel2_SND:
  SND IN borel_measurable (borel CROSS borel)
Proof
  MATCH_MP_TAC MEASURABLE_SND >> REWRITE_TAC[sigma_algebra_borel]
QED

Theorem borel2_fst:
  !g. g IN borel_measurable borel ==>
      (\p. g (FST p)) IN borel_measurable (borel CROSS borel)
Proof
  rpt strip_tac >>
  `(\p:real#real. g (FST p)) = g o FST` by rw[FUN_EQ_THM] >>
  pop_assum SUBST1_TAC >> MATCH_MP_TAC MEASURABLE_COMP >>
  qexists_tac `borel` >> ASM_REWRITE_TAC[borel2_FST]
QED

Theorem borel2_snd:
  !g. g IN borel_measurable borel ==>
      (\p. g (SND p)) IN borel_measurable (borel CROSS borel)
Proof
  rpt strip_tac >>
  `(\p:real#real. g (SND p)) = g o SND` by rw[FUN_EQ_THM] >>
  pop_assum SUBST1_TAC >> MATCH_MP_TAC MEASURABLE_COMP >>
  qexists_tac `borel` >> ASM_REWRITE_TAC[borel2_SND]
QED

Theorem pair_left_measurable:
  !x. (\y. ((x:real),(y:real))) IN measurable borel (borel CROSS borel)
Proof
  gen_tac >>
  MP_TAC (BETA_RULE (ISPECL [``borel``, ``borel``, ``borel``, ``\y:real. (x:real)``,
                             ``\y:real. y``] MEASURABLE_PAIR)) >>
  REWRITE_TAC[sigma_algebra_borel] >> disch_then MATCH_MP_TAC >> conj_tac >| [
    MATCH_MP_TAC MEASURABLE_CONST >>
    REWRITE_TAC[sigma_algebra_borel, space_borel, IN_UNIV],
    `(\y:real. y) = I` by rw[FUN_EQ_THM] >> pop_assum SUBST1_TAC >>
    MATCH_MP_TAC MEASURABLE_I >> REWRITE_TAC[sigma_algebra_borel]]
QED

Theorem pair_right_measurable:
  !y. (\x. ((x:real),(y:real))) IN measurable borel (borel CROSS borel)
Proof
  gen_tac >>
  MP_TAC (BETA_RULE (ISPECL [``borel``, ``borel``, ``borel``, ``\x:real. x``,
                             ``\x:real. (y:real)``] MEASURABLE_PAIR)) >>
  REWRITE_TAC[sigma_algebra_borel] >> disch_then MATCH_MP_TAC >> conj_tac >| [
    `(\x:real. x) = I` by rw[FUN_EQ_THM] >> pop_assum SUBST1_TAC >>
    MATCH_MP_TAC MEASURABLE_I >> REWRITE_TAC[sigma_algebra_borel],
    MATCH_MP_TAC MEASURABLE_CONST >>
    REWRITE_TAC[sigma_algebra_borel, space_borel, IN_UNIV]]
QED

Theorem borel2_section:
  !f x. f IN borel_measurable (borel CROSS borel) ==>
        (\y. f (x,y)) IN borel_measurable borel
Proof
  rpt strip_tac >>
  `(\y. f (x,y)) = f o (\y. (x,y))` by rw[FUN_EQ_THM] >>
  pop_assum SUBST1_TAC >> MATCH_MP_TAC MEASURABLE_COMP >>
  qexists_tac `borel CROSS borel` >> ASM_REWRITE_TAC[pair_left_measurable]
QED

Theorem borel2_section2:
  !f y. f IN borel_measurable (borel CROSS borel) ==>
        (\x. f (x,y)) IN borel_measurable borel
Proof
  rpt strip_tac >>
  `(\x. f (x,y)) = f o (\x. (x,y))` by rw[FUN_EQ_THM] >>
  pop_assum SUBST1_TAC >> MATCH_MP_TAC MEASURABLE_COMP >>
  qexists_tac `borel CROSS borel` >> ASM_REWRITE_TAC[pair_right_measurable]
QED

Theorem cborel2_section:
  !f x. cmeasurable (borel CROSS borel) f ==> cborel (\y. f (x,y))
Proof
  rpt strip_tac >> REWRITE_TAC[cborel_cmeasurable] >>
  MATCH_MP_TAC (BETA_RULE (ISPECL [``borel``, ``borel CROSS borel``,
                                   ``\y:real. ((x:real), y)``,
                                   ``f:real#real->complex``] cmeasurable_comp)) >>
  ASM_REWRITE_TAC[pair_left_measurable]
QED

Theorem cborel2_section2:
  !f y. cmeasurable (borel CROSS borel) f ==> cborel (\x. f (x,y))
Proof
  rpt strip_tac >> REWRITE_TAC[cborel_cmeasurable] >>
  MATCH_MP_TAC (BETA_RULE (ISPECL [``borel``, ``borel CROSS borel``,
                                   ``\x:real. (x, (y:real))``,
                                   ``f:real#real->complex``] cmeasurable_comp)) >>
  ASM_REWRITE_TAC[pair_right_measurable]
QED

Theorem tonelli_lborel_raw[local] =
  TONELLI |> INST_TYPE [alpha |-> ``:real``, beta |-> ``:real``]
          |> Q.SPECL [`m_space lborel`, `m_space lborel`, `measurable_sets lborel`,
                      `measurable_sets lborel`, `measure lborel`, `measure lborel`]
          |> REWRITE_RULE [MEASURE_SPACE_REDUCE, sigma_finite_measure_space_lborel,
                           lborel_reduce]

Theorem fubini_lborel_raw[local] =
  Fubini |> ISPECL [``lborel``, ``lborel``]
         |> REWRITE_RULE [sigma_finite_measure_space_lborel, lborel_reduce]

Theorem tonelli_lborel:
  !f. f IN Borel_measurable (borel CROSS borel) /\ (!p. 0 <= f p) ==>
      (\x. pos_fn_integral lborel (\y. f (x,y))) IN Borel_measurable borel /\
      (\y. pos_fn_integral lborel (\x. f (x,y))) IN Borel_measurable borel /\
      pos_fn_integral lborel (\y. pos_fn_integral lborel (\x. f (x,y))) =
      pos_fn_integral lborel (\x. pos_fn_integral lborel (\y. f (x,y)))
Proof
  rpt gen_tac >> strip_tac >>
  MP_TAC (Q.SPEC `f` tonelli_lborel_raw) >> ASM_REWRITE_TAC[] >>
  strip_tac >> ASM_REWRITE_TAC[] >> metis_tac[]
QED

Theorem rint_param_measurable:
  !f. f IN borel_measurable (borel CROSS borel) /\
      (!x. rintegrable (\y. f (x,y))) ==>
      (\x. rint (\y. f (x,y))) IN borel_measurable borel
Proof
  rpt strip_tac >>
  `Normal o f IN Borel_measurable (borel CROSS borel)`
    by (MATCH_MP_TAC normal_measurable >> ASM_REWRITE_TAC[sigma_algebra_borel2]) >>
  `fn_plus (Normal o f) IN Borel_measurable (borel CROSS borel)`
    by (MATCH_MP_TAC IN_MEASURABLE_BOREL_FN_PLUS >>
        ASM_REWRITE_TAC[sigma_algebra_borel2]) >>
  `fn_minus (Normal o f) IN Borel_measurable (borel CROSS borel)`
    by (MATCH_MP_TAC IN_MEASURABLE_BOREL_FN_MINUS >>
        ASM_REWRITE_TAC[sigma_algebra_borel2]) >>
  `(\x. pos_fn_integral lborel (\y. fn_plus (Normal o f) (x,y))) IN
   Borel_measurable borel`
    by (MP_TAC (Q.SPEC `fn_plus (Normal o f)` tonelli_lborel) >>
        ASM_REWRITE_TAC[FN_PLUS_POS] >> strip_tac) >>
  `(\x. pos_fn_integral lborel (\y. fn_minus (Normal o f) (x,y))) IN
   Borel_measurable borel`
    by (MP_TAC (Q.SPEC `fn_minus (Normal o f)` tonelli_lborel) >>
        ASM_REWRITE_TAC[FN_MINUS_POS] >> strip_tac) >>
  qabbrev_tac `P = \x. pos_fn_integral lborel (\y. fn_plus (Normal o f) (x,y))` >>
  qabbrev_tac `M = \x. pos_fn_integral lborel (\y. fn_minus (Normal o f) (x,y))` >>
  `!x. rint (\y. f (x,y)) = real (P x) - real (M x)`
    by (gen_tac >>
        `integrable lborel (Normal o (\y. f (x,y)))` by fs[rintegrable_def] >>
        `(\y. fn_plus (Normal o f) (x,y)) = fn_plus (Normal o (\y. f (x,y))) /\
         (\y. fn_minus (Normal o f) (x,y)) = fn_minus (Normal o (\y. f (x,y)))`
          by rw[FUN_EQ_THM, fn_plus_def, fn_minus_def] >>
        `P x = pos_fn_integral lborel (fn_plus (Normal o (\y. f (x,y)))) /\
         M x = pos_fn_integral lborel (fn_minus (Normal o (\y. f (x,y))))`
          by (qunabbrev_tac `P` >> qunabbrev_tac `M` >> BETA_TAC >>
              ASM_REWRITE_TAC[]) >>
        `P x <> PosInf /\ M x <> PosInf` by fs[integrable_def] >>
        `0 <= P x /\ 0 <= M x`
          by (ASM_REWRITE_TAC[] >> conj_tac >> MATCH_MP_TAC pos_fn_integral_pos >>
              REWRITE_TAC[FN_PLUS_POS, FN_MINUS_POS, measure_space_lborel]) >>
        `?p q. P x = Normal p /\ M x = Normal q`
          by metis_tac[normal_real, pos_not_neginf] >>
        REWRITE_TAC[rint_def, integral_def] >>
        qpat_x_assum `P x = pos_fn_integral _ _` (SUBST1_TAC o SYM) >>
        qpat_x_assum `M x = pos_fn_integral _ _` (SUBST1_TAC o SYM) >>
        ASM_REWRITE_TAC[extreal_sub_def, real_normal]) >>
  MATCH_MP_TAC in_borel_measurable_sub >>
  qexistsl_tac [`real o P`, `real o M`] >>
  REWRITE_TAC[sigma_algebra_borel, o_THM] >> BETA_TAC >> ASM_REWRITE_TAC[] >>
  conj_tac >> MATCH_MP_TAC in_borel_measurable_from_Borel >>
  ASM_REWRITE_TAC[sigma_algebra_borel]
QED

Theorem rintegrable_cmul:
  !f c. rintegrable f ==> rintegrable (\x. c * f x)
Proof
  metis_tac[rint_cmul]
QED

Theorem rintegrable_mulc:
  !f c. rintegrable f ==> rintegrable (\x. f x * c)
Proof
  rpt strip_tac >> ONCE_REWRITE_TAC[REAL_MUL_COMM] >>
  MATCH_MP_TAC rintegrable_cmul >> ASM_REWRITE_TAC[]
QED

Theorem rintegrable_abs:
  !f. rintegrable f ==> rintegrable (\x. abs (f x))
Proof
  metis_tac[rint_abs]
QED

Theorem rfubini:
  !f g1 g2. f IN borel_measurable (borel CROSS borel) /\
            rintegrable g1 /\ rintegrable g2 /\ (!x. 0 <= g1 x) /\ (!y. 0 <= g2 y) /\
            (!x y. abs (f (x,y)) <= g1 x * g2 y) ==>
            (!x. rintegrable (\y. f (x,y))) /\ (!y. rintegrable (\x. f (x,y))) /\
            rintegrable (\x. rint (\y. f (x,y))) /\
            rintegrable (\y. rint (\x. f (x,y))) /\
            rint (\x. rint (\y. f (x,y))) = rint (\y. rint (\x. f (x,y)))
Proof
  rpt gen_tac >> strip_tac >>
  `!x. rintegrable (\y. f (x,y))`
    by (gen_tac >> MATCH_MP_TAC rintegrable_bound >>
        qexists_tac `\y. g1 x * g2 y` >> BETA_TAC >> ASM_REWRITE_TAC[] >>
        conj_tac >| [
          MATCH_MP_TAC borel2_section >> ASM_REWRITE_TAC[],
          MATCH_MP_TAC rintegrable_cmul >> ASM_REWRITE_TAC[]]) >>
  `!y. rintegrable (\x. f (x,y))`
    by (gen_tac >> MATCH_MP_TAC rintegrable_bound >>
        qexists_tac `\x. g1 x * g2 y` >> BETA_TAC >> ASM_REWRITE_TAC[] >>
        conj_tac >| [
          MATCH_MP_TAC borel2_section2 >> ASM_REWRITE_TAC[],
          MATCH_MP_TAC rintegrable_mulc >> ASM_REWRITE_TAC[]]) >>
  `Normal o f IN Borel_measurable (borel CROSS borel)`
    by (MATCH_MP_TAC normal_measurable >> ASM_REWRITE_TAC[sigma_algebra_borel2]) >>
  `pos_fn_integral lborel
     (\x. pos_fn_integral lborel (\y. (abs o Normal o f) (x,y))) <> PosInf`
    by (`!x. pos_fn_integral lborel (\y. (abs o Normal o f) (x,y)) =
             Normal (rint (\y. abs (f (x,y))))`
          by (gen_tac >>
              `(\y. (abs o Normal o f) (x,y)) = Normal o (\y. abs (f (x,y)))`
                by rw[FUN_EQ_THM, extreal_abs_def] >>
              pop_assum SUBST1_TAC >> MATCH_MP_TAC rint_pos_fn >>
              BETA_TAC >> REWRITE_TAC[ABS_POS] >>
              HO_MATCH_MP_TAC rintegrable_abs >> ASM_REWRITE_TAC[]) >>
        `!x. rint (\y. abs (f (x,y))) <= g1 x * rint g2`
          by (gen_tac >>
              `rint (\y. g1 x * g2 y) = g1 x * rint g2`
                by (qspecl_then [`g2`, `g1 x`] mp_tac rint_cmul >>
                    ASM_REWRITE_TAC[] >> strip_tac) >>
              pop_assum (SUBST1_TAC o SYM) >> MATCH_MP_TAC rint_mono >>
              BETA_TAC >> ASM_REWRITE_TAC[] >> conj_tac >| [
                HO_MATCH_MP_TAC rintegrable_abs >> ASM_REWRITE_TAC[],
                MATCH_MP_TAC rintegrable_cmul >> ASM_REWRITE_TAC[]]) >>
        ASM_REWRITE_TAC[] >>
        `rintegrable (\x. g1 x * rint g2)`
          by (MATCH_MP_TAC rintegrable_mulc >> ASM_REWRITE_TAC[]) >>
        `pos_fn_integral lborel (Normal o (\x. g1 x * rint g2)) =
         Normal (rint (\x. g1 x * rint g2))`
          by (MATCH_MP_TAC rint_pos_fn >> ASM_REWRITE_TAC[] >> BETA_TAC >>
              gen_tac >> MATCH_MP_TAC REAL_LE_MUL >> ASM_REWRITE_TAC[] >>
              MATCH_MP_TAC rint_nonneg >> ASM_REWRITE_TAC[]) >>
        REWRITE_TAC[lt_infty] >> MATCH_MP_TAC let_trans >>
        qexists_tac `Normal (rint (\x. g1 x * rint g2))` >>
        REWRITE_TAC[lt_infty] >>
        pop_assum (SUBST1_TAC o SYM) >>
        MATCH_MP_TAC pos_fn_integral_mono >> REWRITE_TAC[o_THM] >> BETA_TAC >>
        REWRITE_TAC[extreal_of_num_def, extreal_le_eq] >> rpt strip_tac >| [
          MATCH_MP_TAC rint_nonneg >> BETA_TAC >> REWRITE_TAC[ABS_POS],
          ASM_REWRITE_TAC[]]) >>
  MP_TAC (Q.SPEC `Normal o f` fubini_lborel_raw) >> ASM_REWRITE_TAC[] >>
  strip_tac >>
  RULE_ASSUM_TAC (REWRITE_RULE [o_THM]) >>
  `!x. integral lborel (\y. Normal (f (x,y))) = Normal (rint (\y. f (x,y)))`
    by (gen_tac >> `(\y. Normal (f (x,y))) = Normal o (\y. f (x,y))` by rw[FUN_EQ_THM] >>
        pop_assum SUBST1_TAC >> MATCH_MP_TAC rint_normal >> ASM_REWRITE_TAC[]) >>
  `!y. integral lborel (\x. Normal (f (x,y))) = Normal (rint (\x. f (x,y)))`
    by (gen_tac >> `(\x. Normal (f (x,y))) = Normal o (\x. f (x,y))` by rw[FUN_EQ_THM] >>
        pop_assum SUBST1_TAC >> MATCH_MP_TAC rint_normal >> ASM_REWRITE_TAC[]) >>
  ASM_REWRITE_TAC[] >>
  REWRITE_TAC[rintegrable_def, rint_def, o_DEF] >> BETA_TAC >>
  qpat_x_assum `integrable lborel (\x. integral lborel (\y. _))` mp_tac >>
  qpat_x_assum `integrable lborel (\y. integral lborel (\x. _))` mp_tac >>
  qpat_x_assum `integral (lborel CROSS lborel) _ = integral lborel (\y. _)` mp_tac >>
  qpat_x_assum `integral (lborel CROSS lborel) _ = integral lborel (\x. _)` mp_tac >>
  ASM_REWRITE_TAC[real_normal] >> rpt strip_tac >>
  ASM_REWRITE_TAC[real_normal] >> metis_tac[]
QED

Theorem cfubini:
  !f g1 g2. cmeasurable (borel CROSS borel) f /\
            rintegrable g1 /\ rintegrable g2 /\ (!x. 0 <= g1 x) /\ (!y. 0 <= g2 y) /\
            (!x y. modu (f (x,y)) <= g1 x * g2 y) ==>
            (!x. cintegrable (\y. f (x,y))) /\ (!y. cintegrable (\x. f (x,y))) /\
            cintegrable (\x. cint (\y. f (x,y))) /\
            cintegrable (\y. cint (\x. f (x,y))) /\
            cint (\x. cint (\y. f (x,y))) = cint (\y. cint (\x. f (x,y)))
Proof
  rpt gen_tac >> strip_tac >>
  `(\p. RE (f p)) IN borel_measurable (borel CROSS borel) /\
   (\p. IM (f p)) IN borel_measurable (borel CROSS borel)` by fs[cmeasurable_def] >>
  `!x y. abs (RE (f (x,y))) <= g1 x * g2 y /\ abs (IM (f (x,y))) <= g1 x * g2 y`
    by metis_tac[RE_IM_LE_MODU, REAL_LE_TRANS] >>
  MP_TAC (Q.SPECL [`\p. RE (f p)`, `g1`, `g2`] rfubini) >>
  MP_TAC (Q.SPECL [`\p. IM (f p)`, `g1`, `g2`] rfubini) >>
  BETA_TAC >> ASM_REWRITE_TAC[] >> rpt strip_tac >>
  REWRITE_TAC[cintegrable_iff] >> BETA_TAC >> REWRITE_TAC[RE_CINT, IM_CINT] >>
  BETA_TAC >> ASM_REWRITE_TAC[] >>
  TRY (MATCH_MP_TAC cborel2_section >> ASM_REWRITE_TAC[] >> NO_TAC) >>
  TRY (MATCH_MP_TAC cborel2_section2 >> ASM_REWRITE_TAC[] >> NO_TAC) >>
  TRY (REWRITE_TAC[cborel_def] >> BETA_TAC >> REWRITE_TAC[RE_CINT, IM_CINT] >>
       BETA_TAC >> conj_tac >> MATCH_MP_TAC rintegrable_measurable >>
       ASM_REWRITE_TAC[] >> NO_TAC) >>
  ONCE_REWRITE_TAC[cint_def] >> BETA_TAC >> REWRITE_TAC[RE_CINT, IM_CINT] >>
  BETA_TAC >> ASM_REWRITE_TAC[]
QED

val _ = export_theory();

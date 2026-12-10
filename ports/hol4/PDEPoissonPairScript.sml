(* ========================================================================= *)
(* The Hilbert pairs used by the blowup theorems, from explicit Fourier      *)
(* transforms (route of PDEPlancherelTheory.pair_of_fourier).                *)
(*                                                                           *)
(* For a pair (P, Q) we give G in L^1 cap L^2 with fourier_inv G = P         *)
(* everywhere and int |G|^2 <= int P^2, and K = hilbert_symbol * G in L^1    *)
(* with fourier_inv K = Q everywhere. G and K are exp (-a |xi|) times a      *)
(* polynomial of degree <= 1 in |xi| on each half-line, possibly times a     *)
(* phase exp (i d xi), and the phase integrals of such functions are         *)
(* rint_exp_lin_trig (PDEPoissonIntegralsTheory).                            *)
(* ========================================================================= *)

open HolKernel Parse boolLib bossLib;
open realTheory realLib transcTheory limTheory complexTheory seqTheory
     pred_setTheory extrealTheory measureTheory borelTheory real_borelTheory
     lebesgueTheory martingaleTheory lebesgue_measureTheory
     sigma_algebraTheory real_sigmaTheory real_topologyTheory
     derivativeTheory integrationTheory netsTheory combinTheory
     PDECalculusTheory PDEFourierL2Theory PDEComplexIntTheory
     PDEImproperTheory PDEFubiniTheory PDEPoissonIntegralsTheory
     PDEPrincipalValueTheory PDEPlancherelTheory;

val _ = new_theory "PDEPoissonPair";

(* ------------------------------------------------------------------------- *)
(* Phase integrals of exp (-a |xi|) times linear polynomials                 *)
(* ------------------------------------------------------------------------- *)

val bm_tac =
  rpt (FIRST [MATCH_ACCEPT_TAC bm_const, MATCH_ACCEPT_TAC bm_id, CONJ_TAC,
              MATCH_ACCEPT_TAC in_measurable_borel_borel_exp,
              MATCH_ACCEPT_TAC in_measurable_borel_borel_abs,
              MATCH_ACCEPT_TAC cos_borel, MATCH_ACCEPT_TAC sin_borel,
              HO_MATCH_MP_TAC bm_add, HO_MATCH_MP_TAC bm_sub,
              HO_MATCH_MP_TAC bm_mul, HO_MATCH_MP_TAC bm_neg,
              HO_MATCH_MP_TAC bm_exp, HO_MATCH_MP_TAC bm_cos,
              HO_MATCH_MP_TAC bm_sin, HO_MATCH_MP_TAC bm_abs,
              HO_MATCH_MP_TAC bm_pow]);

(* RE / IM normal form of complex products of i, real casts and pairs.       *)
val cplx_tac =
  rewrite_tac[COMPLEX_RE_IM_EQ, RE_MUL, IM_MUL, RE_NEG, IM_NEG, RE_I, IM_I,
              RE_COMPLEX_OF_REAL, IM_COMPLEX_OF_REAL, RE_PAIR, IM_PAIR,
              RE_EXP_I, IM_EXP_I] >>
  REAL_ARITH_TAC;

Theorem den_nz[local]:
  !(a:real) (c:real). 0 < a ==>
    a pow 2 + c pow 2 <> 0 /\ (a pow 2 + c pow 2) pow 2 <> 0
Proof
  rpt gen_tac >> strip_tac >>
  `0 < a pow 2` by (MATCH_MP_TAC REAL_POW_LT >> ASM_REWRITE_TAC[]) >>
  `0 <= c pow 2` by rewrite_tac[REAL_LE_POW2] >>
  `a pow 2 + c pow 2 <> 0` by (rpt (pop_assum mp_tac) >> REAL_ARITH_TAC) >>
  ASM_REWRITE_TAC[] >> MATCH_MP_TAC POW_NZ >> ASM_REWRITE_TAC[]
QED

Theorem cint_phase_zero[local]:
  !(g:real -> complex).
    (\xi:real. exp (i * complex_of_real (0 * xi)) * g xi) = g
Proof
  rewrite_tac[FUN_EQ_THM] >> rpt gen_tac >> BETA_TAC >>
  rewrite_tac[REAL_MUL_LZERO, exp_i_of_real, COS_0, SIN_0] >> cplx_tac
QED

(* The phase integral of a function that is exp (-a xi) times a complex      *)
(* linear polynomial for xi > 0 and exp (a xi) times another for xi < 0.     *)
Theorem cint_exp_lin_poly:
  !(g:real -> complex) (a:real) (c:real) (p0:real) (p1:real) (q0:real)
   (q1:real) (r0:real) (r1:real) (t0:real) (t1:real).
    0 < a /\ cborel g /\
    (!xi:real. 0 < xi ==>
       g xi = complex_of_real (exp (-(a * xi))) *
              (p0 + p1 * xi, q0 + q1 * xi)) /\
    (!xi:real. xi < 0 ==>
       g xi = complex_of_real (exp (a * xi)) *
              (r0 + r1 * xi, t0 + t1 * xi)) ==>
    cintegrable (\xi:real. exp (i * complex_of_real (c * xi)) * g xi) /\
    cint (\xi:real. exp (i * complex_of_real (c * xi)) * g xi) =
    ((a * (p0 + r0) + c * (-q0 - -t0)) / (a pow 2 + c pow 2) +
     ((a pow 2 - c pow 2) * (p1 - r1) + 2 * a * c * (-q1 + -t1)) /
     (a pow 2 + c pow 2) pow 2,
     (a * (q0 + t0) + c * (p0 - r0)) / (a pow 2 + c pow 2) +
     ((a pow 2 - c pow 2) * (q1 - t1) + 2 * a * c * (p1 + r1)) /
     (a pow 2 + c pow 2) pow 2)
Proof
  rpt gen_tac >> strip_tac >>
  `cborel (\xi:real. exp (i * complex_of_real (c * xi)) * g xi)`
    by (rewrite_tac[cborel_cmeasurable] >>
        qspecl_then [`borel`, `\xi:real. exp (i * complex_of_real (c * xi))`,
                     `g`] mp_tac cmeasurable_mul >>
        BETA_TAC >> disch_then MATCH_MP_TAC >>
        rewrite_tac[sigma_algebra_borel] >> conj_tac >|
        [qspecl_then [`borel`, `\xi:real. c * xi`] mp_tac cmeasurable_exp_i >>
         BETA_TAC >> disch_then MATCH_MP_TAC >>
         rewrite_tac[sigma_algebra_borel] >> bm_tac,
         qpat_x_assum `cborel g` mp_tac >> rewrite_tac[cborel_cmeasurable]]) >>
  `(\xi:real. RE (exp (i * complex_of_real (c * xi)) * g xi)) IN
     borel_measurable borel /\
   (\xi:real. IM (exp (i * complex_of_real (c * xi)) * g xi)) IN
     borel_measurable borel`
    by (qpat_x_assum `cborel (\xi. _)` mp_tac >> rewrite_tac[cborel_def] >>
        BETA_TAC >> rewrite_tac[]) >>
  `(!xi:real. 0 < xi ==>
      RE (exp (i * complex_of_real (c * xi)) * g xi) =
      exp (-(a * xi)) * ((p0 + p1 * xi) * cos (c * xi) +
                         (-q0 + -q1 * xi) * sin (c * xi))) /\
   (!xi:real. 0 < xi ==>
      IM (exp (i * complex_of_real (c * xi)) * g xi) =
      exp (-(a * xi)) * ((q0 + q1 * xi) * cos (c * xi) +
                         (p0 + p1 * xi) * sin (c * xi)))`
    by (conj_tac >> gen_tac >> strip_tac >>
        qpat_x_assum `!xi. 0 < xi ==> _` (qspec_then `xi` mp_tac) >>
        ASM_REWRITE_TAC[] >> DISCH_THEN SUBST1_TAC >>
        rewrite_tac[RE_MUL, IM_MUL, RE_EXP_I, IM_EXP_I, RE_COMPLEX_OF_REAL,
                    IM_COMPLEX_OF_REAL, RE_PAIR, IM_PAIR] >>
        REAL_ARITH_TAC) >>
  `(!xi:real. xi < 0 ==>
      RE (exp (i * complex_of_real (c * xi)) * g xi) =
      exp (a * xi) * ((r0 + r1 * xi) * cos (c * xi) +
                       (-t0 + -t1 * xi) * sin (c * xi))) /\
   (!xi:real. xi < 0 ==>
      IM (exp (i * complex_of_real (c * xi)) * g xi) =
      exp (a * xi) * ((t0 + t1 * xi) * cos (c * xi) +
                       (r0 + r1 * xi) * sin (c * xi)))`
    by (conj_tac >> gen_tac >> strip_tac >>
        qpat_x_assum `!xi. xi < 0 ==> _` (qspec_then `xi` mp_tac) >>
        ASM_REWRITE_TAC[] >> DISCH_THEN SUBST1_TAC >>
        rewrite_tac[RE_MUL, IM_MUL, RE_EXP_I, IM_EXP_I, RE_COMPLEX_OF_REAL,
                    IM_COMPLEX_OF_REAL, RE_PAIR, IM_PAIR] >>
        REAL_ARITH_TAC) >>
  `rintegrable (\xi:real. RE (exp (i * complex_of_real (c * xi)) * g xi)) /\
   rint (\xi:real. RE (exp (i * complex_of_real (c * xi)) * g xi)) =
   (a * (p0 + r0) + c * (-q0 - -t0)) / (a pow 2 + c pow 2) +
   ((a pow 2 - c pow 2) * (p1 - r1) + 2 * a * c * (-q1 + -t1)) /
   (a pow 2 + c pow 2) pow 2`
    by (MATCH_MP_TAC rint_exp_lin_trig >> BETA_TAC >> rpt conj_tac >>
        first_assum ACCEPT_TAC) >>
  `rintegrable (\xi:real. IM (exp (i * complex_of_real (c * xi)) * g xi)) /\
   rint (\xi:real. IM (exp (i * complex_of_real (c * xi)) * g xi)) =
   (a * (q0 + t0) + c * (p0 - r0)) / (a pow 2 + c pow 2) +
   ((a pow 2 - c pow 2) * (q1 - t1) + 2 * a * c * (p1 + r1)) /
   (a pow 2 + c pow 2) pow 2`
    by (MATCH_MP_TAC rint_exp_lin_trig >> BETA_TAC >> rpt conj_tac >>
        first_assum ACCEPT_TAC) >>
  conj_tac >|
  [rewrite_tac[cintegrable_iff] >> BETA_TAC >> ASM_REWRITE_TAC[],
   MATCH_MP_TAC cint_eq >> BETA_TAC >> ASM_REWRITE_TAC[RE_PAIR, IM_PAIR]]
QED

Theorem cintegrable_lin_poly:
  !(g:real -> complex) (a:real) (p0:real) (p1:real) (q0:real)
   (q1:real) (r0:real) (r1:real) (t0:real) (t1:real).
    0 < a /\ cborel g /\
    (!xi:real. 0 < xi ==>
       g xi = complex_of_real (exp (-(a * xi))) *
              (p0 + p1 * xi, q0 + q1 * xi)) /\
    (!xi:real. xi < 0 ==>
       g xi = complex_of_real (exp (a * xi)) *
              (r0 + r1 * xi, t0 + t1 * xi)) ==>
    cintegrable g
Proof
  rpt strip_tac >>
  qspecl_then [`g`, `a`, `0`, `p0`, `p1`, `q0`, `q1`, `r0`, `r1`, `t0`, `t1`]
    mp_tac cint_exp_lin_poly >>
  ASM_REWRITE_TAC[cint_phase_zero] >> DISCH_THEN (ACCEPT_TAC o CONJUNCT1)
QED

Theorem cm_mul[local]:
  !(f:real -> complex) (g:real -> complex).
    cmeasurable borel f /\ cmeasurable borel g ==>
    cmeasurable borel (\x. f x * g x)
Proof
  rpt strip_tac >> MATCH_MP_TAC cmeasurable_mul >>
  ASM_REWRITE_TAC[sigma_algebra_borel]
QED

Theorem cm_of_real[local]:
  !(f:real -> real). f IN borel_measurable borel ==>
    cmeasurable borel (\x. complex_of_real (f x))
Proof
  rpt strip_tac >> MATCH_MP_TAC cmeasurable_of_real >>
  ASM_REWRITE_TAC[sigma_algebra_borel]
QED

Theorem cm_exp_i[local]:
  !(t:real -> real). t IN borel_measurable borel ==>
    cmeasurable borel (\x. exp (i * complex_of_real (t x)))
Proof
  rpt strip_tac >> MATCH_MP_TAC cmeasurable_exp_i >>
  ASM_REWRITE_TAC[sigma_algebra_borel]
QED

Theorem cm_hs[local]:
  cmeasurable borel hilbert_symbol
Proof
  rewrite_tac[GSYM cborel_cmeasurable, measurable_hilbert_symbol]
QED

val cm_tac =
  rpt (FIRST [MATCH_ACCEPT_TAC cm_hs, CONJ_TAC, HO_MATCH_MP_TAC cm_mul,
              HO_MATCH_MP_TAC cm_exp_i, HO_MATCH_MP_TAC cm_of_real]) >>
  bm_tac;

val cborel_tac = rewrite_tac[cborel_cmeasurable] >> cm_tac;

val pos_tac =
  gen_tac >> strip_tac >>
  `abs xi = xi` by (qpat_x_assum `0 < xi` mp_tac >> REAL_ARITH_TAC) >>
  `hilbert_symbol xi = -i`
    by (MATCH_MP_TAC hilbert_symbol_of_pos >> first_assum ACCEPT_TAC) >>
  ASM_REWRITE_TAC[] >> cplx_tac;

val neg_tac =
  gen_tac >> strip_tac >>
  `abs xi = -xi` by (qpat_x_assum `xi < 0` mp_tac >> REAL_ARITH_TAC) >>
  `hilbert_symbol xi = i`
    by (MATCH_MP_TAC hilbert_symbol_of_neg >> first_assum ACCEPT_TAC) >>
  ASM_REWRITE_TAC[REAL_MUL_RNEG, REAL_NEG_NEG] >> cplx_tac;

val value_tac =
  qspecl_then [`a`, `c`] mp_tac den_nz >> ASM_REWRITE_TAC[] >>
  rpt (pop_assum kall_tac) >>
  rewrite_tac[complex_of_real, pairTheory.PAIR_EQ] >> strip_tac >> conj_tac >>
  pop_assum mp_tac >> pop_assum mp_tac >> RealField.REAL_FIELD_TAC;

(* The Fourier transform of the conjugate Poisson kernel, up to scaling:     *)
(* the phase integral of hilbert_symbol xi * k exp (-a |xi|).                *)
Theorem cint_symbol_exp_abs:
  !(k:real) (a:real) (c:real). 0 < a ==>
    cintegrable (\xi:real. hilbert_symbol xi *
                           complex_of_real (k * exp (-(a * abs xi)))) /\
    cint (\xi:real. exp (i * complex_of_real (c * xi)) *
                    (hilbert_symbol xi *
                     complex_of_real (k * exp (-(a * abs xi))))) =
    complex_of_real (2 * k * c / (a pow 2 + c pow 2))
Proof
  rpt gen_tac >> strip_tac >>
  `cborel (\xi:real. hilbert_symbol xi *
                     complex_of_real (k * exp (-(a * abs xi))))`
    by cborel_tac >>
  `!xi:real. 0 < xi ==>
     hilbert_symbol xi * complex_of_real (k * exp (-(a * abs xi))) =
     complex_of_real (exp (-(a * xi))) * (0 + 0 * xi, -k + 0 * xi)`
    by pos_tac >>
  `!xi:real. xi < 0 ==>
     hilbert_symbol xi * complex_of_real (k * exp (-(a * abs xi))) =
     complex_of_real (exp (a * xi)) * (0 + 0 * xi, k + 0 * xi)`
    by neg_tac >>
  conj_tac >|
  [MATCH_MP_TAC cintegrable_lin_poly >>
   qexistsl_tac [`a`, `0`, `0`, `-k`, `0`, `0`, `0`, `k`, `0`] >>
   BETA_TAC >> ASM_REWRITE_TAC[],
   qspecl_then [`\xi:real. hilbert_symbol xi *
                           complex_of_real (k * exp (-(a * abs xi)))`,
                `a`, `c`, `0`, `0`, `-k`, `0`, `0`, `0`, `k`, `0`]
     mp_tac cint_exp_lin_poly >>
   BETA_TAC >> ASM_REWRITE_TAC[] >> DISCH_THEN (SUBST1_TAC o CONJUNCT2) >>
   value_tac]
QED

(* The same with hilbert_symbol xi applied twice (the Poisson kernel side).  *)
Theorem cint_symbol_sq_exp_abs:
  !(k:real) (a:real) (c:real). 0 < a ==>
    cintegrable (\xi:real. hilbert_symbol xi * (hilbert_symbol xi *
                           complex_of_real (k * exp (-(a * abs xi))))) /\
    cint (\xi:real. exp (i * complex_of_real (c * xi)) *
                    (hilbert_symbol xi * (hilbert_symbol xi *
                     complex_of_real (k * exp (-(a * abs xi)))))) =
    complex_of_real (-(2 * a * k) / (a pow 2 + c pow 2))
Proof
  rpt gen_tac >> strip_tac >>
  `cborel (\xi:real. hilbert_symbol xi * (hilbert_symbol xi *
                     complex_of_real (k * exp (-(a * abs xi)))))`
    by cborel_tac >>
  `!xi:real. 0 < xi ==>
     hilbert_symbol xi * (hilbert_symbol xi *
       complex_of_real (k * exp (-(a * abs xi)))) =
     complex_of_real (exp (-(a * xi))) * (-k + 0 * xi, 0 + 0 * xi)`
    by pos_tac >>
  `!xi:real. xi < 0 ==>
     hilbert_symbol xi * (hilbert_symbol xi *
       complex_of_real (k * exp (-(a * abs xi)))) =
     complex_of_real (exp (a * xi)) * (-k + 0 * xi, 0 + 0 * xi)`
    by neg_tac >>
  conj_tac >|
  [MATCH_MP_TAC cintegrable_lin_poly >>
   qexistsl_tac [`a`, `-k`, `0`, `0`, `0`, `-k`, `0`, `0`, `0`] >>
   BETA_TAC >> ASM_REWRITE_TAC[],
   qspecl_then [`\xi:real. hilbert_symbol xi * (hilbert_symbol xi *
                           complex_of_real (k * exp (-(a * abs xi))))`,
                `a`, `c`, `-k`, `0`, `0`, `0`, `-k`, `0`, `0`, `0`]
     mp_tac cint_exp_lin_poly >>
   BETA_TAC >> ASM_REWRITE_TAC[] >> DISCH_THEN (SUBST1_TAC o CONJUNCT2) >>
   value_tac]
QED

(* The Fourier transform of the x-derivative of the Poisson kernel, up to    *)
(* scaling: hilbert_symbol xi * k |xi| exp (-a |xi|).                        *)
Theorem cint_symbol_abs_exp_abs:
  !(k:real) (a:real) (c:real). 0 < a ==>
    cintegrable (\xi:real. hilbert_symbol xi *
                   complex_of_real (k * (abs xi * exp (-(a * abs xi))))) /\
    cint (\xi:real. exp (i * complex_of_real (c * xi)) *
                    (hilbert_symbol xi *
                     complex_of_real (k * (abs xi * exp (-(a * abs xi)))))) =
    complex_of_real (4 * a * c * k / (a pow 2 + c pow 2) pow 2)
Proof
  rpt gen_tac >> strip_tac >>
  `cborel (\xi:real. hilbert_symbol xi *
             complex_of_real (k * (abs xi * exp (-(a * abs xi)))))`
    by cborel_tac >>
  `!xi:real. 0 < xi ==>
     hilbert_symbol xi * complex_of_real (k * (abs xi * exp (-(a * abs xi)))) =
     complex_of_real (exp (-(a * xi))) * (0 + 0 * xi, 0 + -k * xi)`
    by pos_tac >>
  `!xi:real. xi < 0 ==>
     hilbert_symbol xi * complex_of_real (k * (abs xi * exp (-(a * abs xi)))) =
     complex_of_real (exp (a * xi)) * (0 + 0 * xi, 0 + -k * xi)`
    by neg_tac >>
  conj_tac >|
  [MATCH_MP_TAC cintegrable_lin_poly >>
   qexistsl_tac [`a`, `0`, `0`, `0`, `-k`, `0`, `0`, `0`, `-k`] >>
   BETA_TAC >> ASM_REWRITE_TAC[],
   qspecl_then [`\xi:real. hilbert_symbol xi *
                   complex_of_real (k * (abs xi * exp (-(a * abs xi))))`,
                `a`, `c`, `0`, `0`, `0`, `-k`, `0`, `0`, `0`, `-k`]
     mp_tac cint_exp_lin_poly >>
   BETA_TAC >> ASM_REWRITE_TAC[] >> DISCH_THEN (SUBST1_TAC o CONJUNCT2) >>
   value_tac]
QED

Theorem cint_symbol_sq_abs_exp_abs:
  !(k:real) (a:real) (c:real). 0 < a ==>
    cintegrable (\xi:real. hilbert_symbol xi * (hilbert_symbol xi *
                   complex_of_real (k * (abs xi * exp (-(a * abs xi)))))) /\
    cint (\xi:real. exp (i * complex_of_real (c * xi)) *
                    (hilbert_symbol xi * (hilbert_symbol xi *
                     complex_of_real (k * (abs xi * exp (-(a * abs xi))))))) =
    complex_of_real
      (-(2 * k * (a pow 2 - c pow 2)) / (a pow 2 + c pow 2) pow 2)
Proof
  rpt gen_tac >> strip_tac >>
  `cborel (\xi:real. hilbert_symbol xi * (hilbert_symbol xi *
             complex_of_real (k * (abs xi * exp (-(a * abs xi))))))`
    by cborel_tac >>
  `!xi:real. 0 < xi ==>
     hilbert_symbol xi * (hilbert_symbol xi *
       complex_of_real (k * (abs xi * exp (-(a * abs xi))))) =
     complex_of_real (exp (-(a * xi))) * (0 + -k * xi, 0 + 0 * xi)`
    by pos_tac >>
  `!xi:real. xi < 0 ==>
     hilbert_symbol xi * (hilbert_symbol xi *
       complex_of_real (k * (abs xi * exp (-(a * abs xi))))) =
     complex_of_real (exp (a * xi)) * (0 + k * xi, 0 + 0 * xi)`
    by neg_tac >>
  conj_tac >|
  [MATCH_MP_TAC cintegrable_lin_poly >>
   qexistsl_tac [`a`, `0`, `-k`, `0`, `0`, `0`, `k`, `0`, `0`] >>
   BETA_TAC >> ASM_REWRITE_TAC[],
   qspecl_then [`\xi:real. hilbert_symbol xi * (hilbert_symbol xi *
                   complex_of_real (k * (abs xi * exp (-(a * abs xi)))))`,
                `a`, `c`, `0`, `-k`, `0`, `0`, `0`, `k`, `0`, `0`]
     mp_tac cint_exp_lin_poly >>
   BETA_TAC >> ASM_REWRITE_TAC[] >> DISCH_THEN (SUBST1_TAC o CONJUNCT2) >>
   value_tac]
QED

Theorem cint_phase_shift:
  !(g:real -> complex) (c:real) (d:real).
    cint (\xi:real. exp (i * complex_of_real (c * xi)) *
                    (exp (i * complex_of_real (d * xi)) * g xi)) =
    cint (\xi:real. exp (i * complex_of_real ((c + d) * xi)) * g xi)
Proof
  rpt gen_tac >> MATCH_MP_TAC cint_cong >> gen_tac >> BETA_TAC >>
  rewrite_tac[REAL_ADD_RDISTRIB, exp_i_of_real, COS_ADD, SIN_ADD] >> cplx_tac
QED

Theorem cint_phase_shift_symbol:
  !(g:real -> complex) (c:real) (d:real).
    cint (\xi:real. exp (i * complex_of_real (c * xi)) *
                    (hilbert_symbol xi *
                     (exp (i * complex_of_real (d * xi)) * g xi))) =
    cint (\xi:real. exp (i * complex_of_real ((c + d) * xi)) *
                    (hilbert_symbol xi * g xi))
Proof
  rpt gen_tac >> MATCH_MP_TAC cint_cong >> gen_tac >> BETA_TAC >>
  rewrite_tac[REAL_ADD_RDISTRIB, exp_i_of_real, COS_ADD, SIN_ADD] >> cplx_tac
QED

Theorem cintegrable_phase_mul[local]:
  !(h:real -> complex) (d:real). cintegrable h ==>
    cintegrable (\xi:real. exp (i * complex_of_real (d * xi)) * h xi)
Proof
  rpt strip_tac >> MATCH_MP_TAC cintegrable_bound >>
  qexists_tac `\x. modu (h x)` >> rpt conj_tac >|
  [rewrite_tac[cborel_cmeasurable] >> HO_MATCH_MP_TAC cm_mul >> conj_tac >|
   [HO_MATCH_MP_TAC cm_exp_i >> bm_tac,
    fs[cintegrable_def, cborel_cmeasurable]],
   MATCH_MP_TAC cintegrable_modu >> first_assum ACCEPT_TAC,
   gen_tac >> BETA_TAC >>
   rewrite_tac[MODU_MUL, modu_exp_i, REAL_MUL_LID, REAL_LE_REFL]]
QED

(* The Fourier side of the Poisson kernel itself: k exp (-a |xi|).           *)
Theorem cint_exp_abs_real:
  !(k:real) (a:real) (c:real). 0 < a ==>
    cintegrable (\xi:real. complex_of_real (k * exp (-(a * abs xi)))) /\
    cint (\xi:real. exp (i * complex_of_real (c * xi)) *
                    complex_of_real (k * exp (-(a * abs xi)))) =
    complex_of_real (2 * a * k / (a pow 2 + c pow 2))
Proof
  rpt gen_tac >> strip_tac >>
  `cborel (\xi:real. complex_of_real (k * exp (-(a * abs xi))))`
    by cborel_tac >>
  `!xi:real. 0 < xi ==>
     complex_of_real (k * exp (-(a * abs xi))) =
     complex_of_real (exp (-(a * xi))) * (k + 0 * xi, 0 + 0 * xi)`
    by pos_tac >>
  `!xi:real. xi < 0 ==>
     complex_of_real (k * exp (-(a * abs xi))) =
     complex_of_real (exp (a * xi)) * (k + 0 * xi, 0 + 0 * xi)`
    by neg_tac >>
  conj_tac >|
  [MATCH_MP_TAC cintegrable_lin_poly >>
   qexistsl_tac [`a`, `k`, `0`, `0`, `0`, `k`, `0`, `0`, `0`] >>
   BETA_TAC >> ASM_REWRITE_TAC[],
   qspecl_then [`\xi:real. complex_of_real (k * exp (-(a * abs xi)))`,
                `a`, `c`, `k`, `0`, `0`, `0`, `k`, `0`, `0`, `0`]
     mp_tac cint_exp_lin_poly >>
   BETA_TAC >> ASM_REWRITE_TAC[] >> DISCH_THEN (SUBST1_TAC o CONJUNCT2) >>
   value_tac]
QED

(* ------------------------------------------------------------------------- *)
(* L^2 bounds                                                                *)
(* ------------------------------------------------------------------------- *)

Theorem exp_sq[local]:
  !(y:real). exp y pow 2 = exp (2 * y)
Proof
  gen_tac >> rewrite_tac[POW_2, GSYM transcTheory.EXP_ADD] >> AP_TERM_TAC >>
  REAL_ARITH_TAC
QED

Theorem modu_symbol_sq_le[local]:
  !(xi:real) (r:real).
    modu (hilbert_symbol xi * complex_of_real r) pow 2 <= r pow 2
Proof
  rpt gen_tac >> rewrite_tac[MODU_MUL, MODU_REAL, POW_MUL, REAL_POW2_ABS] >>
  `modu (hilbert_symbol xi) pow 2 <= 1 pow 2`
    by (MATCH_MP_TAC POW_LE >>
        rewrite_tac[MODU_POS, norm_hilbert_symbol_le_one]) >>
  `modu (hilbert_symbol xi) pow 2 * r pow 2 <= 1 pow 2 * r pow 2`
    by (MATCH_MP_TAC REAL_LE_RMUL_IMP >> ASM_REWRITE_TAC[REAL_LE_POW2]) >>
  pop_assum mp_tac >> rewrite_tac[POW_ONE, REAL_MUL_LID]
QED

Theorem modu_real_sq[local]:
  !(r:real). modu (complex_of_real r) pow 2 = r pow 2
Proof
  rewrite_tac[MODU_REAL, REAL_POW2_ABS]
QED

Theorem cL2_bound[local]:
  !(f:real -> complex) (h:real -> real).
    cborel f /\ rintegrable h /\ (!x. modu (f x) pow 2 <= h x) ==> cL2 f
Proof
  rpt strip_tac >> rewrite_tac[cL2_def, GSYM rintegrable_def] >>
  ASM_REWRITE_TAC[] >> MATCH_MP_TAC rintegrable_bound >>
  qexists_tac `h` >> BETA_TAC >> ASM_REWRITE_TAC[ABS_POW2] >>
  HO_MATCH_MP_TAC bm_pow >>
  qspecl_then [`borel`, `f`] mp_tac cmeasurable_modu >>
  rewrite_tac[sigma_algebra_borel] >> DISCH_THEN MATCH_MP_TAC >>
  ASM_REWRITE_TAC[GSYM cborel_cmeasurable]
QED

Theorem rint_sq_le_of_bound[local]:
  !(f:real -> complex) (h:real -> real) (P:real -> real).
    cL2 f /\ rintegrable h /\ (!x. modu (f x) pow 2 <= h x) /\
    rint h <= rint (\x. P x pow 2) ==>
    rint (\x. modu (f x) pow 2) <= rint (\x. P x pow 2)
Proof
  rpt strip_tac >> MATCH_MP_TAC REAL_LE_TRANS >> qexists_tac `rint h` >>
  ASM_REWRITE_TAC[] >> MATCH_MP_TAC rint_mono >> BETA_TAC >>
  ASM_REWRITE_TAC[] >>
  qpat_x_assum `cL2 f` mp_tac >> rewrite_tac[cL2_def, GSYM rintegrable_def] >>
  DISCH_THEN (ACCEPT_TAC o CONJUNCT2)
QED

Theorem rint_cmul_exp_abs[local]:
  !(k:real) (a:real). 0 < a ==>
    rintegrable (\xi:real. k pow 2 * exp (-(2 * a * abs xi))) /\
    rint (\xi:real. k pow 2 * exp (-(2 * a * abs xi))) =
    k pow 2 * (2 / (2 * a))
Proof
  rpt gen_tac >> strip_tac >>
  `0 < 2 * a` by (pop_assum mp_tac >> REAL_ARITH_TAC) >>
  qspec_then `2 * a` mp_tac rint_exp_abs >> ASM_REWRITE_TAC[] >> strip_tac >>
  qspecl_then [`\s:real. exp (-(2 * a * abs s))`, `k pow 2`] mp_tac
    rint_cmul >>
  BETA_TAC >> ASM_REWRITE_TAC[] >> DISCH_THEN ACCEPT_TAC
QED

Theorem rint_cmul_sq_exp_abs[local]:
  !(k:real) (a:real). 0 < a ==>
    rintegrable (\xi:real. k pow 2 * (xi pow 2 * exp (-(2 * a * abs xi)))) /\
    rint (\xi:real. k pow 2 * (xi pow 2 * exp (-(2 * a * abs xi)))) =
    k pow 2 * (4 / (2 * a) pow 3)
Proof
  rpt gen_tac >> strip_tac >>
  `0 < 2 * a` by (pop_assum mp_tac >> REAL_ARITH_TAC) >>
  qspec_then `2 * a` mp_tac rint_sq_exp_abs >> ASM_REWRITE_TAC[] >>
  strip_tac >>
  qspecl_then [`\s:real. s pow 2 * exp (-(2 * a * abs s))`, `k pow 2`]
    mp_tac rint_cmul >>
  BETA_TAC >> ASM_REWRITE_TAC[] >> DISCH_THEN ACCEPT_TAC
QED

Theorem modu_symbol_exp_abs_sq_le[local]:
  !(k:real) (a:real) (xi:real).
    modu (hilbert_symbol xi *
          complex_of_real (k * exp (-(a * abs xi)))) pow 2 <=
    k pow 2 * exp (-(2 * a * abs xi))
Proof
  rpt gen_tac >> MATCH_MP_TAC REAL_LE_TRANS >>
  qexists_tac `(k * exp (-(a * abs xi))) pow 2` >>
  rewrite_tac[modu_symbol_sq_le, POW_MUL, exp_sq] >>
  `(2:real) * -(a * abs xi) = -((2:real) * a * abs xi)`
    by rewrite_tac[REAL_MUL_RNEG, REAL_MUL_ASSOC] >>
  ASM_REWRITE_TAC[REAL_LE_REFL]
QED

Theorem modu_real_exp_abs_sq_le[local]:
  !(k:real) (a:real) (xi:real).
    modu (complex_of_real (k * exp (-(a * abs xi)))) pow 2 <=
    k pow 2 * exp (-(2 * a * abs xi))
Proof
  rpt gen_tac >> rewrite_tac[modu_real_sq, POW_MUL, exp_sq] >>
  `(2:real) * -(a * abs xi) = -((2:real) * a * abs xi)`
    by rewrite_tac[REAL_MUL_RNEG, REAL_MUL_ASSOC] >>
  ASM_REWRITE_TAC[REAL_LE_REFL]
QED

Theorem modu_phase_symbol_abs_exp_abs_sq_le[local]:
  !(k:real) (a:real) (d:real) (xi:real).
    modu (exp (i * complex_of_real (d * xi)) *
          (hilbert_symbol xi *
           complex_of_real (k * (abs xi * exp (-(a * abs xi)))))) pow 2 <=
    k pow 2 * (xi pow 2 * exp (-(2 * a * abs xi)))
Proof
  rpt gen_tac >> rewrite_tac[Once MODU_MUL, modu_exp_i, REAL_MUL_LID] >>
  MATCH_MP_TAC REAL_LE_TRANS >>
  qexists_tac `(k * (abs xi * exp (-(a * abs xi)))) pow 2` >>
  rewrite_tac[modu_symbol_sq_le, POW_MUL, REAL_POW2_ABS, exp_sq] >>
  `(2:real) * -(a * abs xi) = -((2:real) * a * abs xi)`
    by rewrite_tac[REAL_MUL_RNEG, REAL_MUL_ASSOC] >>
  ASM_REWRITE_TAC[REAL_LE_REFL]
QED

Theorem cL2_symbol_exp_abs:
  !(k:real) (a:real). 0 < a ==>
    cL2 (\xi:real. hilbert_symbol xi *
                   complex_of_real (k * exp (-(a * abs xi))))
Proof
  rpt gen_tac >> strip_tac >> MATCH_MP_TAC cL2_bound >>
  qexists_tac `\xi:real. k pow 2 * exp (-(2 * a * abs xi))` >> BETA_TAC >>
  rpt conj_tac >|
  [cborel_tac,
   qspecl_then [`k`, `a`] mp_tac rint_cmul_exp_abs >> ASM_REWRITE_TAC[] >>
   DISCH_THEN (ACCEPT_TAC o CONJUNCT1),
   rewrite_tac[modu_symbol_exp_abs_sq_le]]
QED

Theorem cL2_real_exp_abs:
  !(k:real) (a:real). 0 < a ==>
    cL2 (\xi:real. complex_of_real (k * exp (-(a * abs xi))))
Proof
  rpt gen_tac >> strip_tac >> MATCH_MP_TAC cL2_bound >>
  qexists_tac `\xi:real. k pow 2 * exp (-(2 * a * abs xi))` >> BETA_TAC >>
  rpt conj_tac >|
  [cborel_tac,
   qspecl_then [`k`, `a`] mp_tac rint_cmul_exp_abs >> ASM_REWRITE_TAC[] >>
   DISCH_THEN (ACCEPT_TAC o CONJUNCT1),
   rewrite_tac[modu_real_exp_abs_sq_le]]
QED

Theorem cL2_phase_symbol_abs_exp_abs:
  !(k:real) (a:real) (d:real). 0 < a ==>
    cL2 (\xi:real. exp (i * complex_of_real (d * xi)) *
                   (hilbert_symbol xi *
                    complex_of_real (k * (abs xi * exp (-(a * abs xi))))))
Proof
  rpt gen_tac >> strip_tac >> MATCH_MP_TAC cL2_bound >>
  qexists_tac `\xi:real. k pow 2 * (xi pow 2 * exp (-(2 * a * abs xi)))` >>
  BETA_TAC >> rpt conj_tac >|
  [cborel_tac,
   qspecl_then [`k`, `a`] mp_tac rint_cmul_sq_exp_abs >> ASM_REWRITE_TAC[] >>
   DISCH_THEN (ACCEPT_TAC o CONJUNCT1),
   rewrite_tac[modu_phase_symbol_abs_exp_abs_sq_le]]
QED

(* ------------------------------------------------------------------------- *)
(* The three pairs: values of the inverse transforms and of the L^2 norms.   *)
(* ------------------------------------------------------------------------- *)

Theorem pi_facts[local]:
  !(b:real). 0 < b ==> pi <> 0 /\ b <> 0 /\ 0 < 2 * pi * b
Proof
  gen_tac >> strip_tac >> assume_tac PI_POS >>
  `0 < 2 * pi * b`
    by (MATCH_MP_TAC REAL_LT_MUL >> conj_tac >|
        [qpat_x_assum `0 < pi` mp_tac >> REAL_ARITH_TAC,
         first_assum ACCEPT_TAC]) >>
  rpt conj_tac >|
  [qpat_x_assum `0 < pi` mp_tac >> REAL_ARITH_TAC,
   qpat_x_assum `0 < b` mp_tac >> REAL_ARITH_TAC,
   first_assum ACCEPT_TAC]
QED

Theorem sum_sq_pos[local]:
  !(b:real) (y:real). 0 < b ==>
    0 < b pow 2 + y pow 2 /\ 0 < y pow 2 + b pow 2
Proof
  rpt gen_tac >> strip_tac >>
  `0 < b pow 2` by (MATCH_MP_TAC REAL_POW_LT >> first_assum ACCEPT_TAC) >>
  `0 <= y pow 2` by rewrite_tac[REAL_LE_POW2] >>
  rpt (pop_assum mp_tac) >> REAL_ARITH_TAC
QED

val field_tac =
  rpt (qpat_x_assum `_ <> (0:real)` mp_tac) >> rpt (pop_assum kall_tac) >>
  RealField.REAL_FIELD_TAC;

val ae_tac =
  rewrite_tac[] >> MATCH_ACCEPT_TAC (MATCH_MP AE_T measure_space_lborel);

Theorem contl_of_diffl_imp[local]:
  !P f l x. (P ==> (f diffl l) x) ==> P ==> f contl x
Proof
  metis_tac[DIFF_CONT]
QED

Theorem contl_of_diffl[local]:
  !f l x. (f diffl l) x ==> f contl x
Proof
  metis_tac[DIFF_CONT]
QED

(* Reduces a goal f contl x, f a lambda term, to the side conditions of      *)
(* Diff.DIFF_CONV f at x.                                                    *)
fun contl_conv_tac (asl, w) =
  let
    val (cf, x) = dest_comb w
    val th = SPEC x (Diff.DIFF_CONV (rand cf))
  in
    if is_imp_only (concl th) then
      MATCH_MP_TAC (MATCH_MP contl_of_diffl_imp th) (asl, w)
    else ACCEPT_TAC (MATCH_MP contl_of_diffl th) (asl, w)
  end;

(* Level 3: -(A x) / (x^2 + b^2) and A b / (x^2 + b^2).                      *)
Theorem l3_fourier_inv_G[local]:
  !(A:real) (b:real) (x:real). 0 < b ==>
    fourier_inv (\xi:real. hilbert_symbol xi *
      complex_of_real (-(pi * A) * exp (-(2 * pi * b * abs xi)))) x =
    complex_of_real (-(A * x) / (x pow 2 + b pow 2))
Proof
  rpt gen_tac >> strip_tac >>
  qspec_then `b` mp_tac pi_facts >> ASM_REWRITE_TAC[] >> strip_tac >>
  rewrite_tac[fourier_inv_alt] >> BETA_TAC >>
  qspecl_then [`-(pi * A)`, `2 * pi * b`, `2 * pi * x`] mp_tac
    cint_symbol_exp_abs >>
  ASM_REWRITE_TAC[] >> DISCH_THEN (SUBST1_TAC o CONJUNCT2) >> AP_TERM_TAC >>
  qspecl_then [`2 * pi * b`, `2 * pi * x`] mp_tac den_nz >>
  ASM_REWRITE_TAC[] >> strip_tac >>
  qspecl_then [`b`, `x`] mp_tac sum_sq_pos >> ASM_REWRITE_TAC[] >>
  strip_tac >>
  `x pow 2 + b pow 2 <> 0` by (pop_assum mp_tac >> REAL_ARITH_TAC) >>
  field_tac
QED

Theorem l3_fourier_inv_K[local]:
  !(A:real) (b:real) (x:real). 0 < b ==>
    fourier_inv (\xi:real. hilbert_symbol xi * (hilbert_symbol xi *
      complex_of_real (-(pi * A) * exp (-(2 * pi * b * abs xi))))) x =
    complex_of_real (A * b / (x pow 2 + b pow 2))
Proof
  rpt gen_tac >> strip_tac >>
  qspec_then `b` mp_tac pi_facts >> ASM_REWRITE_TAC[] >> strip_tac >>
  rewrite_tac[fourier_inv_alt] >> BETA_TAC >>
  qspecl_then [`-(pi * A)`, `2 * pi * b`, `2 * pi * x`] mp_tac
    cint_symbol_sq_exp_abs >>
  ASM_REWRITE_TAC[] >> DISCH_THEN (SUBST1_TAC o CONJUNCT2) >> AP_TERM_TAC >>
  qspecl_then [`2 * pi * b`, `2 * pi * x`] mp_tac den_nz >>
  ASM_REWRITE_TAC[] >> strip_tac >>
  qspecl_then [`b`, `x`] mp_tac sum_sq_pos >> ASM_REWRITE_TAC[] >>
  strip_tac >>
  `x pow 2 + b pow 2 <> 0` by (pop_assum mp_tac >> REAL_ARITH_TAC) >>
  field_tac
QED

Theorem l3_rint_P_sq[local]:
  !(A:real) (b:real). 0 < b ==>
    rint (\x:real. (-(A * x) / (x pow 2 + b pow 2)) pow 2) =
    A pow 2 * (pi / (2 * b))
Proof
  rpt gen_tac >> strip_tac >>
  `(\x:real. (-(A * x) / (x pow 2 + b pow 2)) pow 2) =
   (\x:real. A pow 2 * (x / (b pow 2 + x pow 2)) pow 2)`
    by (rewrite_tac[FUN_EQ_THM] >> qx_gen_tac `x` >> BETA_TAC >>
        qspecl_then [`b`, `x`] mp_tac sum_sq_pos >> ASM_REWRITE_TAC[] >>
        strip_tac >>
        `b pow 2 + x pow 2 <> 0 /\ x pow 2 + b pow 2 <> 0`
          by (NTAC 2 (pop_assum mp_tac) >> REAL_ARITH_TAC) >>
        field_tac) >>
  pop_assum SUBST1_TAC >>
  qspec_then `b` mp_tac integral_sq_conjugate_poisson_lintegrable >>
  ASM_REWRITE_TAC[] >> strip_tac >>
  qspecl_then [`\x:real. (x / (b pow 2 + x pow 2)) pow 2`, `A pow 2`]
    mp_tac lint_cmul >>
  BETA_TAC >> ASM_REWRITE_TAC[] >> strip_tac >>
  `(\x:real. A pow 2 * (x / (b pow 2 + x pow 2)) pow 2) IN
     borel_measurable borel`
    by (MATCH_MP_TAC contl_borel >> qx_gen_tac `x` >> contl_conv_tac >>
        qspecl_then [`b`, `x`] mp_tac sum_sq_pos >> ASM_REWRITE_TAC[] >>
        REAL_ARITH_TAC) >>
  qspec_then `\x:real. A pow 2 * (x / (b pow 2 + x pow 2)) pow 2`
    mp_tac lintegrable_rintegrable >>
  BETA_TAC >> ASM_REWRITE_TAC[] >> DISCH_THEN (ACCEPT_TAC o CONJUNCT2)
QED

Theorem l3_sq_le[local]:
  !(A:real) (b:real). 0 < b ==>
    rint (\xi:real. modu (hilbert_symbol xi *
      complex_of_real (-(pi * A) * exp (-(2 * pi * b * abs xi)))) pow 2) <=
    rint (\x:real. (-(A * x) / (x pow 2 + b pow 2)) pow 2)
Proof
  rpt gen_tac >> strip_tac >>
  qspec_then `b` mp_tac pi_facts >> ASM_REWRITE_TAC[] >> strip_tac >>
  qspecl_then [`-(pi * A)`, `2 * pi * b`] mp_tac cL2_symbol_exp_abs >>
  ASM_REWRITE_TAC[] >> strip_tac >>
  qspecl_then [`-(pi * A)`, `2 * pi * b`] mp_tac rint_cmul_exp_abs >>
  ASM_REWRITE_TAC[] >> strip_tac >>
  qspecl_then [`A`, `b`] mp_tac l3_rint_P_sq >> ASM_REWRITE_TAC[] >>
  strip_tac >>
  `(-(pi * A)) pow 2 * ((2:real) / ((2:real) * ((2:real) * pi * b))) =
   A pow 2 * (pi / ((2:real) * b))`
    by field_tac >>
  HO_MATCH_MP_TAC rint_sq_le_of_bound >>
  qexists_tac
    `\xi:real. (-(pi * A)) pow 2 * exp (-(2 * (2 * pi * b) * abs xi))` >>
  BETA_TAC >> ASM_REWRITE_TAC[modu_symbol_exp_abs_sq_le, REAL_LE_REFL]
QED

(* Level 3.5: the x-derivative of the Poisson kernel, scaled and translated. *)
Theorem l35_fourier_inv_G[local]:
  !(C:real) (b:real) (x0:real) (x:real). 0 < b ==>
    fourier_inv (\xi:real. exp (i * complex_of_real (-(2 * pi * x0) * xi)) *
      (hilbert_symbol xi * complex_of_real (-(2 * pi pow 2 * C) *
        (abs xi * exp (-(2 * pi * b * abs xi)))))) x =
    complex_of_real
      (C * (-(2 * b * (x - x0)) / (b pow 2 + (x - x0) pow 2) pow 2))
Proof
  rpt gen_tac >> strip_tac >>
  qspec_then `b` mp_tac pi_facts >> ASM_REWRITE_TAC[] >> strip_tac >>
  rewrite_tac[fourier_inv_alt] >> BETA_TAC >>
  qspecl_then [`\xi:real. hilbert_symbol xi * complex_of_real
                 (-(2 * pi pow 2 * C) *
                  (abs xi * exp (-(2 * pi * b * abs xi))))`,
               `2 * pi * x`, `-(2 * pi * x0)`] mp_tac cint_phase_shift >>
  BETA_TAC >> DISCH_THEN SUBST1_TAC >>
  qspecl_then [`-(2 * pi pow 2 * C)`, `2 * pi * b`,
               `2 * pi * x + -(2 * pi * x0)`] mp_tac cint_symbol_abs_exp_abs >>
  ASM_REWRITE_TAC[] >> DISCH_THEN (SUBST1_TAC o CONJUNCT2) >> AP_TERM_TAC >>
  qspecl_then [`2 * pi * b`, `2 * pi * x + -(2 * pi * x0)`] mp_tac den_nz >>
  ASM_REWRITE_TAC[] >> strip_tac >>
  qspecl_then [`b`, `x - x0`] mp_tac den_nz >> ASM_REWRITE_TAC[] >>
  strip_tac >> field_tac
QED

Theorem l35_fourier_inv_K[local]:
  !(C:real) (b:real) (x0:real) (x:real). 0 < b ==>
    fourier_inv (\xi:real. hilbert_symbol xi *
      (exp (i * complex_of_real (-(2 * pi * x0) * xi)) *
       (hilbert_symbol xi * complex_of_real (-(2 * pi pow 2 * C) *
         (abs xi * exp (-(2 * pi * b * abs xi))))))) x =
    complex_of_real
      (C * ((b pow 2 - (x - x0) pow 2) / (b pow 2 + (x - x0) pow 2) pow 2))
Proof
  rpt gen_tac >> strip_tac >>
  qspec_then `b` mp_tac pi_facts >> ASM_REWRITE_TAC[] >> strip_tac >>
  rewrite_tac[fourier_inv_alt] >> BETA_TAC >>
  qspecl_then [`\xi:real. hilbert_symbol xi * complex_of_real
                 (-(2 * pi pow 2 * C) *
                  (abs xi * exp (-(2 * pi * b * abs xi))))`,
               `2 * pi * x`, `-(2 * pi * x0)`] mp_tac
    cint_phase_shift_symbol >>
  BETA_TAC >> DISCH_THEN SUBST1_TAC >>
  qspecl_then [`-(2 * pi pow 2 * C)`, `2 * pi * b`,
               `2 * pi * x + -(2 * pi * x0)`] mp_tac
    cint_symbol_sq_abs_exp_abs >>
  ASM_REWRITE_TAC[] >> DISCH_THEN (SUBST1_TAC o CONJUNCT2) >> AP_TERM_TAC >>
  qspecl_then [`2 * pi * b`, `2 * pi * x + -(2 * pi * x0)`] mp_tac den_nz >>
  ASM_REWRITE_TAC[] >> strip_tac >>
  qspecl_then [`b`, `x - x0`] mp_tac den_nz >> ASM_REWRITE_TAC[] >>
  strip_tac >> field_tac
QED

Theorem l35_cintegrable_G[local]:
  !(C:real) (b:real) (x0:real). 0 < b ==>
    cintegrable (\xi:real. exp (i * complex_of_real (-(2 * pi * x0) * xi)) *
      (hilbert_symbol xi * complex_of_real (-(2 * pi pow 2 * C) *
        (abs xi * exp (-(2 * pi * b * abs xi))))))
Proof
  rpt gen_tac >> strip_tac >>
  qspec_then `b` mp_tac pi_facts >> ASM_REWRITE_TAC[] >> strip_tac >>
  qspecl_then [`-(2 * pi pow 2 * C)`, `2 * pi * b`, `0`] mp_tac
    cint_symbol_abs_exp_abs >>
  ASM_REWRITE_TAC[] >> strip_tac >>
  qspecl_then [`\xi:real. hilbert_symbol xi * complex_of_real
                 (-(2 * pi pow 2 * C) *
                  (abs xi * exp (-(2 * pi * b * abs xi))))`,
               `-(2 * pi * x0)`] mp_tac cintegrable_phase_mul >>
  BETA_TAC >> ASM_REWRITE_TAC[]
QED

Theorem l35_cintegrable_K[local]:
  !(C:real) (b:real) (x0:real). 0 < b ==>
    cintegrable (\xi:real. hilbert_symbol xi *
      (exp (i * complex_of_real (-(2 * pi * x0) * xi)) *
       (hilbert_symbol xi * complex_of_real (-(2 * pi pow 2 * C) *
         (abs xi * exp (-(2 * pi * b * abs xi)))))))
Proof
  rpt gen_tac >> strip_tac >>
  qspec_then `b` mp_tac pi_facts >> ASM_REWRITE_TAC[] >> strip_tac >>
  `(\xi:real. hilbert_symbol xi *
      (exp (i * complex_of_real (-(2 * pi * x0) * xi)) *
       (hilbert_symbol xi * complex_of_real (-(2 * pi pow 2 * C) *
         (abs xi * exp (-(2 * pi * b * abs xi))))))) =
   (\xi:real. exp (i * complex_of_real (-(2 * pi * x0) * xi)) *
      (hilbert_symbol xi * (hilbert_symbol xi *
       complex_of_real (-(2 * pi pow 2 * C) *
         (abs xi * exp (-(2 * pi * b * abs xi)))))))`
    by (rewrite_tac[FUN_EQ_THM] >> gen_tac >> BETA_TAC >> cplx_tac) >>
  pop_assum SUBST1_TAC >>
  qspecl_then [`-(2 * pi pow 2 * C)`, `2 * pi * b`, `0`] mp_tac
    cint_symbol_sq_abs_exp_abs >>
  ASM_REWRITE_TAC[] >> strip_tac >>
  qspecl_then [`\xi:real. hilbert_symbol xi * (hilbert_symbol xi *
                 complex_of_real (-(2 * pi pow 2 * C) *
                   (abs xi * exp (-(2 * pi * b * abs xi)))))`,
               `-(2 * pi * x0)`] mp_tac cintegrable_phase_mul >>
  BETA_TAC >> ASM_REWRITE_TAC[]
QED

Theorem l35_rint_P_sq[local]:
  !(C:real) (b:real) (x0:real). 0 < b ==>
    rint (\x:real. (C * (-(2 * b * (x - x0)) /
                         (b pow 2 + (x - x0) pow 2) pow 2)) pow 2) =
    4 * b pow 2 * C pow 2 * (pi / (16 * b pow 5))
Proof
  rpt gen_tac >> strip_tac >>
  `(\x:real. (C * (-(2 * b * (x - x0)) /
                   (b pow 2 + (x - x0) pow 2) pow 2)) pow 2) =
   (\x:real. 4 * b pow 2 * C pow 2 *
             ((x - x0) pow 2 / (b pow 2 + (x - x0) pow 2) pow 4))`
    by (rewrite_tac[FUN_EQ_THM] >> qx_gen_tac `x` >> BETA_TAC >>
        qspecl_then [`b`, `x - x0`] mp_tac den_nz >> ASM_REWRITE_TAC[] >>
        strip_tac >>
        `(b pow 2 + (x - x0) pow 2) pow 4 <> 0`
          by (MATCH_MP_TAC POW_NZ >> first_assum ACCEPT_TAC) >>
        field_tac) >>
  pop_assum SUBST1_TAC >>
  qspecl_then [`b`, `x0`] mp_tac integral_quart_poisson_translate >>
  ASM_REWRITE_TAC[] >> strip_tac >>
  qspecl_then [`\x:real. (x - x0) pow 2 / (b pow 2 + (x - x0) pow 2) pow 4`,
               `4 * b pow 2 * C pow 2`] mp_tac lint_cmul >>
  BETA_TAC >> ASM_REWRITE_TAC[] >> strip_tac >>
  `(\x:real. 4 * b pow 2 * C pow 2 *
             ((x - x0) pow 2 / (b pow 2 + (x - x0) pow 2) pow 4)) IN
     borel_measurable borel`
    by (MATCH_MP_TAC contl_borel >> qx_gen_tac `x` >> contl_conv_tac >>
        qspecl_then [`b`, `x - x0`] mp_tac den_nz >> ASM_REWRITE_TAC[] >>
        strip_tac >> MATCH_MP_TAC POW_NZ >> first_assum ACCEPT_TAC) >>
  qspec_then `\x:real. 4 * b pow 2 * C pow 2 *
                ((x - x0) pow 2 / (b pow 2 + (x - x0) pow 2) pow 4)`
    mp_tac lintegrable_rintegrable >>
  BETA_TAC >> ASM_REWRITE_TAC[] >> DISCH_THEN (ACCEPT_TAC o CONJUNCT2)
QED

Theorem l35_sq_le[local]:
  !(C:real) (b:real) (x0:real). 0 < b ==>
    rint (\xi:real. modu (exp (i * complex_of_real (-(2 * pi * x0) * xi)) *
      (hilbert_symbol xi * complex_of_real (-(2 * pi pow 2 * C) *
        (abs xi * exp (-(2 * pi * b * abs xi)))))) pow 2) <=
    rint (\x:real. (C * (-(2 * b * (x - x0)) /
                         (b pow 2 + (x - x0) pow 2) pow 2)) pow 2)
Proof
  rpt gen_tac >> strip_tac >>
  qspec_then `b` mp_tac pi_facts >> ASM_REWRITE_TAC[] >> strip_tac >>
  qspecl_then [`-(2 * pi pow 2 * C)`, `2 * pi * b`, `-(2 * pi * x0)`] mp_tac
    cL2_phase_symbol_abs_exp_abs >>
  ASM_REWRITE_TAC[] >> strip_tac >>
  qspecl_then [`-(2 * pi pow 2 * C)`, `2 * pi * b`] mp_tac
    rint_cmul_sq_exp_abs >>
  ASM_REWRITE_TAC[] >> strip_tac >>
  qspecl_then [`C`, `b`, `x0`] mp_tac l35_rint_P_sq >> ASM_REWRITE_TAC[] >>
  strip_tac >>
  `(-((2:real) * pi pow 2 * C)) pow 2 *
   ((4:real) / ((2:real) * ((2:real) * pi * b)) pow 3) =
   (4:real) * b pow 2 * C pow 2 * (pi / ((16:real) * b pow 5))` by field_tac >>
  HO_MATCH_MP_TAC rint_sq_le_of_bound >>
  qexists_tac `\xi:real. (-(2 * pi pow 2 * C)) pow 2 *
                 (xi pow 2 * exp (-(2 * (2 * pi * b) * abs xi)))` >>
  BETA_TAC >>
  ASM_REWRITE_TAC[modu_phase_symbol_abs_exp_abs_sq_le, REAL_LE_REFL]
QED

(* The Poisson kernel e / (e^2 + x^2) and the conjugate kernel.              *)
Theorem poisson_fourier_inv_G[local]:
  !(e:real) (x:real). 0 < e ==>
    fourier_inv (\xi:real. complex_of_real
      (pi * exp (-(2 * pi * e * abs xi)))) x =
    complex_of_real (e / (e pow 2 + x pow 2))
Proof
  rpt gen_tac >> strip_tac >>
  qspec_then `e` mp_tac pi_facts >> ASM_REWRITE_TAC[] >> strip_tac >>
  rewrite_tac[fourier_inv_alt] >> BETA_TAC >>
  qspecl_then [`pi`, `2 * pi * e`, `2 * pi * x`] mp_tac cint_exp_abs_real >>
  ASM_REWRITE_TAC[] >> DISCH_THEN (SUBST1_TAC o CONJUNCT2) >> AP_TERM_TAC >>
  qspecl_then [`2 * pi * e`, `2 * pi * x`] mp_tac den_nz >>
  ASM_REWRITE_TAC[] >> strip_tac >>
  qspecl_then [`e`, `x`] mp_tac den_nz >> ASM_REWRITE_TAC[] >>
  strip_tac >> field_tac
QED

Theorem poisson_fourier_inv_K[local]:
  !(e:real) (x:real). 0 < e ==>
    fourier_inv (\xi:real. hilbert_symbol xi * complex_of_real
      (pi * exp (-(2 * pi * e * abs xi)))) x =
    complex_of_real (x / (e pow 2 + x pow 2))
Proof
  rpt gen_tac >> strip_tac >>
  qspec_then `e` mp_tac pi_facts >> ASM_REWRITE_TAC[] >> strip_tac >>
  rewrite_tac[fourier_inv_alt] >> BETA_TAC >>
  qspecl_then [`pi`, `2 * pi * e`, `2 * pi * x`] mp_tac cint_symbol_exp_abs >>
  ASM_REWRITE_TAC[] >> DISCH_THEN (SUBST1_TAC o CONJUNCT2) >> AP_TERM_TAC >>
  qspecl_then [`2 * pi * e`, `2 * pi * x`] mp_tac den_nz >>
  ASM_REWRITE_TAC[] >> strip_tac >>
  qspecl_then [`e`, `x`] mp_tac den_nz >> ASM_REWRITE_TAC[] >>
  strip_tac >> field_tac
QED

Theorem poisson_rint_P_sq[local]:
  !(e:real). 0 < e ==>
    rint (\x:real. (e / (e pow 2 + x pow 2)) pow 2) =
    e pow 2 * (pi / (2 * e pow 3))
Proof
  rpt gen_tac >> strip_tac >>
  `(\x:real. (e / (e pow 2 + x pow 2)) pow 2) =
   (\x:real. e pow 2 * (1 / (x pow 2 + e pow 2) pow 2))`
    by (rewrite_tac[FUN_EQ_THM] >> qx_gen_tac `x` >> BETA_TAC >>
        qspecl_then [`e`, `x`] mp_tac den_nz >> ASM_REWRITE_TAC[] >>
        strip_tac >>
        `x pow 2 + e pow 2 <> 0 /\ (x pow 2 + e pow 2) pow 2 <> 0`
          by (ONCE_REWRITE_TAC[REAL_ADD_SYM] >> ASM_REWRITE_TAC[]) >>
        field_tac) >>
  pop_assum SUBST1_TAC >>
  qspec_then `e` mp_tac integral_inv_sq_poisson >>
  ASM_REWRITE_TAC[] >> strip_tac >>
  qspecl_then [`\x:real. 1 / (x pow 2 + e pow 2) pow 2`, `e pow 2`]
    mp_tac lint_cmul >>
  BETA_TAC >> ASM_REWRITE_TAC[] >> strip_tac >>
  `(\x:real. e pow 2 * (1 / (x pow 2 + e pow 2) pow 2)) IN
     borel_measurable borel`
    by (MATCH_MP_TAC contl_borel >> qx_gen_tac `x` >> contl_conv_tac >>
        rpt conj_tac >> TRY (MATCH_MP_TAC POW_NZ) >>
        qspecl_then [`e`, `x`] mp_tac sum_sq_pos >> ASM_REWRITE_TAC[] >>
        REAL_ARITH_TAC) >>
  qspec_then `\x:real. e pow 2 * (1 / (x pow 2 + e pow 2) pow 2)`
    mp_tac lintegrable_rintegrable >>
  BETA_TAC >> ASM_REWRITE_TAC[] >> DISCH_THEN (ACCEPT_TAC o CONJUNCT2)
QED

Theorem poisson_sq_le[local]:
  !(e:real). 0 < e ==>
    rint (\xi:real. modu (complex_of_real
      (pi * exp (-(2 * pi * e * abs xi)))) pow 2) <=
    rint (\x:real. (e / (e pow 2 + x pow 2)) pow 2)
Proof
  rpt gen_tac >> strip_tac >>
  qspec_then `e` mp_tac pi_facts >> ASM_REWRITE_TAC[] >> strip_tac >>
  qspecl_then [`pi`, `2 * pi * e`] mp_tac cL2_real_exp_abs >>
  ASM_REWRITE_TAC[] >> strip_tac >>
  qspecl_then [`pi`, `2 * pi * e`] mp_tac rint_cmul_exp_abs >>
  ASM_REWRITE_TAC[] >> strip_tac >>
  qspec_then `e` mp_tac poisson_rint_P_sq >> ASM_REWRITE_TAC[] >>
  strip_tac >>
  `pi pow 2 * ((2:real) / ((2:real) * ((2:real) * pi * e))) =
   e pow 2 * (pi / ((2:real) * e pow 3))`
    by field_tac >>
  HO_MATCH_MP_TAC rint_sq_le_of_bound >>
  qexists_tac `\xi:real. pi pow 2 * exp (-(2 * (2 * pi * e) * abs xi))` >>
  BETA_TAC >> ASM_REWRITE_TAC[modu_real_exp_abs_sq_le, REAL_LE_REFL]
QED

(* ------------------------------------------------------------------------- *)
(* The pairs, by the bridge pair_of_fourier (PDEPlancherelTheory).           *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The pair families used by PDEBlowupScript.sml and the Lean-named pairs.   *)
(* ------------------------------------------------------------------------- *)

(* Level 3: the vorticity -(A x) / (x^2 + b^2) of the stretching model and   *)
(* the x-derivative A b / (x^2 + b^2) of its velocity A atn (x / b).         *)
Theorem stretching_poisson_pair:
  !(A:real) (b:real). 0 < b ==>
    is_hilbert_pair (\x:real. -(A * x) / (x pow 2 + b pow 2))
                    (\x:real. A * b / (x pow 2 + b pow 2))
Proof
  rpt gen_tac >> strip_tac >>
  qspec_then `b` mp_tac pi_facts >> ASM_REWRITE_TAC[] >> strip_tac >>
  MATCH_MP_TAC pair_of_fourier >>
  qexistsl_tac
    [`\xi:real. hilbert_symbol xi *
        complex_of_real (-(pi * A) * exp (-(2 * pi * b * abs xi)))`,
     `\xi:real. hilbert_symbol xi * (hilbert_symbol xi *
        complex_of_real (-(pi * A) * exp (-(2 * pi * b * abs xi))))`] >>
  BETA_TAC >> rpt conj_tac >|
  [qspecl_then [`-(pi * A)`, `2 * pi * b`, `0`] mp_tac cint_symbol_exp_abs >>
   ASM_REWRITE_TAC[] >> DISCH_THEN (ACCEPT_TAC o CONJUNCT1),
   qspecl_then [`-(pi * A)`, `2 * pi * b`] mp_tac cL2_symbol_exp_abs >>
   ASM_REWRITE_TAC[],
   gen_tac >> MATCH_MP_TAC l3_fourier_inv_G >> first_assum ACCEPT_TAC,
   MATCH_MP_TAC l3_sq_le >> first_assum ACCEPT_TAC,
   qspecl_then [`-(pi * A)`, `2 * pi * b`, `0`] mp_tac
     cint_symbol_sq_exp_abs >>
   ASM_REWRITE_TAC[] >> DISCH_THEN (ACCEPT_TAC o CONJUNCT1),
   ae_tac,
   gen_tac >> MATCH_MP_TAC l3_fourier_inv_K >> first_assum ACCEPT_TAC]
QED

(* Level 3.5: C times the x-derivative of the Poisson kernel of height b,    *)
(* translated by x0, and C times its Hilbert transform.                      *)
Theorem gclm_deriv_poisson_pair:
  !(C:real) (b:real) (x0:real). 0 < b ==>
    is_hilbert_pair
      (\x:real. C * (-(2 * b * (x - x0)) / (b pow 2 + (x - x0) pow 2) pow 2))
      (\x:real. C * ((b pow 2 - (x - x0) pow 2) /
                     (b pow 2 + (x - x0) pow 2) pow 2))
Proof
  rpt gen_tac >> strip_tac >>
  qspec_then `b` mp_tac pi_facts >> ASM_REWRITE_TAC[] >> strip_tac >>
  MATCH_MP_TAC pair_of_fourier >>
  qexistsl_tac
    [`\xi:real. exp (i * complex_of_real (-(2 * pi * x0) * xi)) *
        (hilbert_symbol xi * complex_of_real (-(2 * pi pow 2 * C) *
          (abs xi * exp (-(2 * pi * b * abs xi)))))`,
     `\xi:real. hilbert_symbol xi *
        (exp (i * complex_of_real (-(2 * pi * x0) * xi)) *
         (hilbert_symbol xi * complex_of_real (-(2 * pi pow 2 * C) *
           (abs xi * exp (-(2 * pi * b * abs xi))))))`] >>
  BETA_TAC >> rpt conj_tac >|
  [MATCH_MP_TAC l35_cintegrable_G >> first_assum ACCEPT_TAC,
   qspecl_then [`-(2 * pi pow 2 * C)`, `2 * pi * b`, `-(2 * pi * x0)`]
     mp_tac cL2_phase_symbol_abs_exp_abs >>
   ASM_REWRITE_TAC[],
   gen_tac >> MATCH_MP_TAC l35_fourier_inv_G >> first_assum ACCEPT_TAC,
   MATCH_MP_TAC l35_sq_le >> first_assum ACCEPT_TAC,
   MATCH_MP_TAC l35_cintegrable_K >> first_assum ACCEPT_TAC,
   ae_tac,
   gen_tac >> MATCH_MP_TAC l35_fourier_inv_K >> first_assum ACCEPT_TAC]
QED

(* PDE.Analysis.isHilbertPair_poisson.                                       *)
Theorem isHilbertPair_poisson:
  !(e:real). 0 < e ==>
    is_hilbert_pair (\x:real. e / (e pow 2 + x pow 2))
                    (\x:real. x / (e pow 2 + x pow 2))
Proof
  rpt gen_tac >> strip_tac >>
  qspec_then `e` mp_tac pi_facts >> ASM_REWRITE_TAC[] >> strip_tac >>
  MATCH_MP_TAC pair_of_fourier >>
  qexistsl_tac
    [`\xi:real. complex_of_real (pi * exp (-(2 * pi * e * abs xi)))`,
     `\xi:real. hilbert_symbol xi *
        complex_of_real (pi * exp (-(2 * pi * e * abs xi)))`] >>
  BETA_TAC >> rpt conj_tac >|
  [qspecl_then [`pi`, `2 * pi * e`, `0`] mp_tac cint_exp_abs_real >>
   ASM_REWRITE_TAC[] >> DISCH_THEN (ACCEPT_TAC o CONJUNCT1),
   qspecl_then [`pi`, `2 * pi * e`] mp_tac cL2_real_exp_abs >>
   ASM_REWRITE_TAC[],
   gen_tac >> MATCH_MP_TAC poisson_fourier_inv_G >> first_assum ACCEPT_TAC,
   MATCH_MP_TAC poisson_sq_le >> first_assum ACCEPT_TAC,
   qspecl_then [`pi`, `2 * pi * e`, `0`] mp_tac cint_symbol_exp_abs >>
   ASM_REWRITE_TAC[] >> DISCH_THEN (ACCEPT_TAC o CONJUNCT1),
   ae_tac,
   gen_tac >> MATCH_MP_TAC poisson_fourier_inv_K >> first_assum ACCEPT_TAC]
QED

(* PDE.Analysis.isHilbertPair_deriv_poisson: C = 1, x0 = 0 in the family.    *)
Theorem isHilbertPair_deriv_poisson:
  !(e:real). 0 < e ==>
    is_hilbert_pair (\x:real. -(2 * e * x) / (e pow 2 + x pow 2) pow 2)
                    (\x:real. (e pow 2 - x pow 2) / (e pow 2 + x pow 2) pow 2)
Proof
  rpt gen_tac >> strip_tac >>
  qspecl_then [`1`, `e`, `0`] mp_tac gclm_deriv_poisson_pair >>
  ASM_REWRITE_TAC[REAL_SUB_RZERO, REAL_MUL_LID]
QED

val _ = export_theory();

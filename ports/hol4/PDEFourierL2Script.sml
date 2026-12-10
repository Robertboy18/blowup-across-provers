(* ========================================================================= *)
(* The Fourier transform on L^2(R), the Hilbert transform as the L^2         *)
(* Fourier multiplier -i sgn(xi), and Hilbert pairs of real functions.       *)
(*                                                                           *)
(* Ports of LeanPDE's PDE.Analysis.ComplexL2, hilbertSymbol,                 *)
(* hilbertMultiplier, hilbertTransform (PDE/Analysis/Fourier/                *)
(* HilbertTransform.lean) and IsHilbertPair (.../RealPair.lean).             *)
(*                                                                           *)
(* Representation. An element of Lean's ComplexL2 = Lp C 2 volume is an      *)
(* a.e. class of square-integrable functions R -> C. Here such an element is *)
(* a function f : real -> complex with Borel measurable real and imaginary   *)
(* parts and integrable |f|^2 (cL2 f); statements about L^2 elements are     *)
(* made up to "AE x::lborel". Integrals are Lebesgue integrals on lborel,    *)
(* Lebesgue measure on the Borel sets (Mathlib's volume on R).               *)
(*                                                                           *)
(* Mathlib's Fourier transform is 𝓕 f xi = ∫ exp(-2 pi i x xi) f x dx and    *)
(* its inverse 𝓕⁻ g x = ∫ exp(2 pi i xi x) g xi dxi (fourier, fourier_inv).  *)
(* On L^2 the transform is the unique continuous extension from L^1 ∩ L^2;   *)
(* its value at f is the L^2 limit of the transforms of the truncations      *)
(* f 1_[-n,n], which lie in L^1 ∩ L^2 and tend to f in L^2 (fourier_L2,      *)
(* fourier_inv_L2; Rudin, Real and Complex Analysis, Theorem 9.13).          *)
(* ========================================================================= *)

open HolKernel Parse boolLib bossLib;
open realTheory realLib transcTheory complexTheory seqTheory pred_setTheory
     extrealTheory measureTheory borelTheory real_borelTheory lebesgueTheory
     martingaleTheory lebesgue_measureTheory;

val _ = new_theory "PDEFourierL2";

(* The Lebesgue integral on lborel of a real function, as a real number:     *)
(* Mathlib's Bochner integral for the integrable functions it is used on.    *)
Definition rint_def:
  rint (f : real -> real) = real (integral lborel (Normal o f))
End

(* Complex functions on R: Borel measurable, integrable, square integrable.  *)
Definition cborel_def:
  cborel (f : real -> complex) <=>
    (\x. RE (f x)) IN borel_measurable borel /\
    (\x. IM (f x)) IN borel_measurable borel
End

Definition cintegrable_def:
  cintegrable (f : real -> complex) <=>
    cborel f /\ integrable lborel (Normal o (\x. modu (f x)))
End

(* The integral of a complex function, by real and imaginary parts.          *)
Definition cint_def:
  cint (f : real -> complex) : complex =
    (rint (\x. RE (f x)), rint (\x. IM (f x)))
End

(* PDE.Analysis.ComplexL2: square-integrable complex functions on R.         *)
Definition cL2_def:
  cL2 (f : real -> complex) <=>
    cborel f /\ integrable lborel (Normal o (\x. modu (f x) pow 2))
End

(* Convergence in L^2: the integral of |fs n - g|^2, an extended real that   *)
(* is +oo when |fs n - g|^2 is not integrable, tends to 0.                   *)
Definition l2_tendsto_def:
  l2_tendsto (fs : num -> real -> complex) (g : real -> complex) <=>
    !e. 0 < e ==> ?N. !n. N <= n ==>
      pos_fn_integral lborel (\x. Normal (modu (fs n x - g x) pow 2)) <
      Normal e
End

(* Mathlib's Fourier integral 𝓕 f xi = ∫ exp(-2 pi i x xi) f x dx and the    *)
(* inverse Fourier integral 𝓕⁻ g x = ∫ exp(2 pi i xi x) g xi dxi.            *)
Definition fourier_def:
  fourier (f : real -> complex) (xi : real) =
    cint (\x. exp (i * complex_of_real (-(2 * pi * x * xi))) * f x)
End

Definition fourier_inv_def:
  fourier_inv (g : real -> complex) (x : real) =
    cint (\xi. exp (i * complex_of_real (2 * pi * xi * x)) * g xi)
End

(* The truncation f 1_[-n,n].                                                *)
Definition trunc_def:
  trunc (n : num) (f : real -> complex) (x : real) =
    if abs x <= &n then f x else 0
End

(* The Fourier transform on L^2 and its inverse: L^2 limits of the Fourier   *)
(* integrals of the truncations.                                             *)
Definition fourier_L2_def:
  fourier_L2 (f : real -> complex) =
    @g. cL2 g /\ l2_tendsto (\n. fourier (trunc n f)) g
End

Definition fourier_inv_L2_def:
  fourier_inv_L2 (g : real -> complex) =
    @f. cL2 f /\ l2_tendsto (\n. fourier_inv (trunc n g)) f
End

(* PDE.Analysis.hilbertSymbol: -i sgn xi, with the value 0 at xi = 0.        *)
Definition hilbert_symbol_def:
  hilbert_symbol (xi : real) : complex =
    if xi < 0 then i else if 0 < xi then -i else 0
End

(* PDE.Analysis.hilbertMultiplier: multiplication by the symbol.             *)
Definition hilbert_multiplier_def:
  hilbert_multiplier (f : real -> complex) (xi : real) =
    hilbert_symbol xi * f xi
End

(* PDE.Analysis.hilbertTransform = 𝓕⁻ ∘ hilbertMultiplier ∘ 𝓕 on L^2.        *)
Definition hilbert_transform_def:
  hilbert_transform (f : real -> complex) =
    fourier_inv_L2 (hilbert_multiplier (fourier_L2 f))
End

(* PDE.Analysis.IsHilbertPair w v: some f in complex L^2 equals w a.e. and   *)
(* its Hilbert transform equals v a.e.                                       *)
Definition is_hilbert_pair_def:
  is_hilbert_pair (w : real -> real) (v : real -> real) <=>
    ?f. cL2 f /\ (AE x::lborel. complex_of_real (w x) = f x) /\
        (AE x::lborel. complex_of_real (v x) = hilbert_transform f x)
End

(* ------------------------------------------------------------------------- *)
(* The Hilbert symbol (PDE.Analysis.hilbertSymbol_zero, _of_neg, _of_pos,    *)
(* norm_hilbertSymbol_le_one, norm_hilbertSymbol_of_ne_zero,                 *)
(* hilbertSymbol_sq_of_ne_zero, measurable_hilbertSymbol).                   *)
(* ------------------------------------------------------------------------- *)

Theorem hilbert_symbol_zero:
  hilbert_symbol 0 = 0
Proof
  rewrite_tac[hilbert_symbol_def, REAL_LT_REFL]
QED

Theorem hilbert_symbol_of_neg:
  !xi. xi < 0 ==> hilbert_symbol xi = i
Proof
  rpt strip_tac >> asm_rewrite_tac[hilbert_symbol_def]
QED

Theorem hilbert_symbol_of_pos:
  !xi. 0 < xi ==> hilbert_symbol xi = -i
Proof
  rpt strip_tac >>
  `~(xi < 0)` by (pop_assum mp_tac >> REAL_ARITH_TAC) >>
  asm_rewrite_tac[hilbert_symbol_def]
QED

Theorem modu_i[local]:
  modu i = 1
Proof
  rewrite_tac[modu, i, RE, IM] >>
  `(0:real) pow 2 + 1 pow 2 = 1` by REAL_ARITH_TAC >>
  pop_assum SUBST1_TAC >> rewrite_tac[SQRT_1]
QED

Theorem norm_hilbert_symbol_of_ne_zero:
  !xi. xi <> 0 ==> modu (hilbert_symbol xi) = 1
Proof
  rpt strip_tac >>
  `xi < 0 \/ 0 < xi` by (pop_assum mp_tac >> REAL_ARITH_TAC) >| [
    drule hilbert_symbol_of_neg >> disch_then SUBST1_TAC >>
    rewrite_tac[modu_i],
    drule hilbert_symbol_of_pos >> disch_then SUBST1_TAC >>
    rewrite_tac[MODU_NEG, modu_i]]
QED

Theorem norm_hilbert_symbol_le_one:
  !xi. modu (hilbert_symbol xi) <= 1
Proof
  gen_tac >> Cases_on `xi = 0` >| [
    asm_rewrite_tac[hilbert_symbol_zero, MODU_0, REAL_LE_01],
    drule norm_hilbert_symbol_of_ne_zero >> disch_then SUBST1_TAC >>
    rewrite_tac[REAL_LE_REFL]]
QED

Theorem i_mul_i[local]:
  i * i = -1
Proof
  rewrite_tac[i, complex_mul, RE, IM, complex_neg, complex_of_num,
              complex_of_real] >>
  rewrite_tac[pairTheory.PAIR_EQ] >> REAL_ARITH_TAC
QED

Theorem hilbert_symbol_sq_of_ne_zero:
  !xi. xi <> 0 ==> hilbert_symbol xi * hilbert_symbol xi = -1
Proof
  rpt strip_tac >>
  `xi < 0 \/ 0 < xi` by (pop_assum mp_tac >> REAL_ARITH_TAC) >| [
    drule hilbert_symbol_of_neg >> disch_then SUBST1_TAC >>
    rewrite_tac[i_mul_i],
    drule hilbert_symbol_of_pos >> disch_then SUBST1_TAC >>
    rewrite_tac[COMPLEX_NEG_MUL2, i_mul_i]]
QED

Theorem measurable_hilbert_symbol:
  cborel hilbert_symbol
Proof
  rewrite_tac[cborel_def] >> conj_tac >| [
    MATCH_MP_TAC in_borel_measurable_const >> qexists_tac `0` >>
    rewrite_tac[sigma_algebra_borel] >>
    rw[hilbert_symbol_def, i, complex_neg, RE, IM, complex_of_num,
       complex_of_real],
    MATCH_MP_TAC in_borel_measurable_sub >>
    qexists_tac `real_sigma$indicator {x | x < 0}` >>
    qexists_tac `real_sigma$indicator {x | 0 < x}` >>
    rewrite_tac[sigma_algebra_borel] >> rpt conj_tac >| [
      MATCH_MP_TAC borel_measurable_indicator >>
      rewrite_tac[sigma_algebra_borel, borel_measurable_sets_less],
      MATCH_MP_TAC borel_measurable_indicator >>
      rewrite_tac[sigma_algebra_borel, borel_measurable_sets_gr],
      rw[hilbert_symbol_def, real_sigmaTheory.indicator, i, complex_neg, RE,
         IM, complex_of_num, complex_of_real] >>
      rpt (pop_assum mp_tac) >> REAL_ARITH_TAC]]
QED

val _ = export_theory ();

(* ========================================================================= *)
(* The Hilbert transform on L^2(R) as the Fourier multiplier -i sgn xi, and  *)
(* Hilbert pairs of real functions (PDEAtlas                                 *)
(* PDE/Analysis/Fourier/HilbertTransform.lean and .../RealPair.lean).        *)
(*                                                                           *)
(* Functions on R are functions on real^1, as in HOL Light's Multivariate    *)
(* library; lspace (:real^1) (&2) is the set of measurable functions with    *)
(* integrable square norm, and "f = g a.e." is negligible {x | ~(f x = g x)}. *)
(*                                                                           *)
(* The Fourier transform has Mathlib's normalization                         *)
(*   fourier_integral f xi = integral e^(-2 pi i x xi) f(x) dx,              *)
(*   fourier_integral_inv f x = integral e^(2 pi i x xi) f(xi) dxi.          *)
(* Mathlib extends the Schwartz Fourier transform to L^2 by continuity, and  *)
(* MeasureTheory.Lp.fourier_toTemperedDistribution_eq shows that the result  *)
(* is the tempered-distribution Fourier transform: for f in L^2 the L^2      *)
(* function F f is characterized (a.e.) by                                   *)
(*   integral (phi * F f) = integral (fourier_integral phi * f)              *)
(* for every Schwartz function phi, and likewise for the inverse with        *)
(* fourier_integral_inv (fourierInv_toTemperedDistribution_eq). We take this *)
(* characterization as the definition of l2_fourier and l2_fourier_inv. The  *)
(* existence of such a function is proved in pde_l2_ops.ml                   *)
(* (L2_FOURIER_EXISTS, L2_FOURIER_INV_EXISTS) and its a.e. uniqueness in     *)
(* pde_l2_hilbert.ml (L2_FOURIER_UNIQUE, L2_FOURIER_INV_UNIQUE).             *)
(* ========================================================================= *)

needs "Autoformalization/fourier_transform.ml";;

prioritize_real();;

(* PDE.Analysis.ComplexL2: complex L^2(R) (Lean: Lp C 2 volume on R). *)
let complex_l2 = new_definition
 `complex_l2 = lspace (:real^1) (&2):(real^1->complex)->bool`;;

(* The Fourier integral and the inverse Fourier integral on R (Mathlib's     *)
(* instances Real.instFourierTransform and Real.instFourierTransformInv).    *)
let fourier_integral = new_definition
 `fourier_integral (f:real->complex) (xi:real) =
    integral (:real^1)
      (\x. cexp(--(Cx(&2 * pi) * ii * Cx(drop x) * Cx xi)) * f(drop x))`;;

let fourier_integral_inv = new_definition
 `fourier_integral_inv (f:real->complex) (x:real) =
    integral (:real^1)
      (\xi. cexp(Cx(&2 * pi) * ii * Cx x * Cx(drop xi)) * f(drop xi))`;;

(* The Fourier transform on L^2 and its inverse (Mathlib                     *)
(* MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ and its symm).                    *)
let l2_fourier = new_definition
 `l2_fourier (f:real^1->complex) =
    @g:real^1->complex.
      g IN complex_l2 /\
      !h. schwartz h
          ==> integral (:real^1) (\x. g x * h(drop x)) =
              integral (:real^1) (\x. f x * fourier_integral h (drop x))`;;

let l2_fourier_inv = new_definition
 `l2_fourier_inv (g:real^1->complex) =
    @f:real^1->complex.
      f IN complex_l2 /\
      !h. schwartz h
          ==> integral (:real^1) (\x. f x * h(drop x)) =
              integral (:real^1) (\x. g x * fourier_integral_inv h (drop x))`;;

(* PDE.Analysis.hilbertSymbol: -i sgn xi, with value 0 at xi = 0. *)
let hilbert_symbol = new_definition
 `hilbert_symbol (xi:real) =
    if xi < &0 then ii else if &0 < xi then --ii else Cx(&0)`;;

(* PDE.Analysis.hilbertMultiplier: multiplication by the symbol. *)
let hilbert_multiplier = new_definition
 `hilbert_multiplier (g:real^1->complex) =
    \xi. hilbert_symbol(drop xi) * g xi`;;

(* PDE.Analysis.hilbertTransform = F^-1 o hilbertMultiplier o F. *)
let hilbert_transform = new_definition
 `hilbert_transform (f:real^1->complex) =
    l2_fourier_inv (hilbert_multiplier (l2_fourier f))`;;

(* PDE.Analysis.IsHilbertPair: there is f in complex L^2(R) with omega = f   *)
(* a.e. and v = hilbertTransform f a.e.                                      *)
let is_hilbert_pair = new_definition
 `is_hilbert_pair (w:real->real) (v:real->real) <=>
    ?f:real^1->complex.
      f IN complex_l2 /\
      negligible {x | ~(Cx(w(drop x)) = f x)} /\
      negligible {x | ~(Cx(v(drop x)) = hilbert_transform f x)}`;;

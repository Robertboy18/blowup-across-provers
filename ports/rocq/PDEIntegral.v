(** * The Lebesgue integral on the real line, as an absolute Henstock-Kurzweil integral

    Mathlib's [Integrable f] (for [f : R -> R] and Lebesgue measure) and the Bochner integral
    [∫ x, f x] are defined here without measure theory. A countably additive Lebesgue measure
    cannot be built from the axioms of the Rocq standard library alone (it needs countable
    choice), so the port uses the gauge integral, which needs none:

    - [HKint f a b I]: the Henstock-Kurzweil (gauge) integral of [f] on [[a, b]] is [I]. For
      every [eps > 0] there is a gauge [d > 0] such that every [d]-fine tagged partition of
      [[a, b]] has a Riemann sum within [eps] of [I].
    - [Integrable f]: [f] and [|f|] are gauge integrable on every compact interval and the
      integrals of [|f|] are bounded. A function on [[a, b]] is Lebesgue integrable exactly
      when it and its absolute value are Henstock-Kurzweil integrable, with the same integral
      (R. A. Gordon, The Integrals of Lebesgue, Denjoy, Perron, and Henstock, AMS 1994,
      Theorem 9.13 and Corollary 9.14; R. G. Bartle, A Modern Theory of Integration, AMS
      2001, Theorem 6.11). By monotone convergence, [f] is then Lebesgue integrable on the
      whole line exactly when the integrals of [|f|] over [[a, b]] are bounded. Gauge
      integrable functions are measurable, so this also covers the measurability part of
      Mathlib's [Integrable] (AEStronglyMeasurable).
    - [integral f]: by dominated convergence the limit of the integrals over [[-n, n]] when
      [f] is integrable, and 0 otherwise, as for Mathlib's Bochner integral.
    - [IntegrableOn f S] and [set_integral S f]: through the indicator function of [S]. For a
      measurable set [S] they agree with Mathlib's [IntegrableOn f S] and [∫ x in S, f x],
      which integrate against the restricted measure; the port uses them for open sets only. *)

From Stdlib Require Import Reals Lra List.
From PDEPort Require Import PDEBase.
Import ListNotations.
Local Open Scope R_scope.

(** ** Tagged partitions and Riemann sums *)

(* A tagged partition of [[a, b]], as the list of pairs [(t_i, x_i)] of a tag and a right
   endpoint: the intervals [[x_(i-1), x_i]] with [x_0 = a] cover [[a, b]] in order and each
   tag lies in its interval. *)
Fixpoint tagged_partition (a b : R) (P : list (R * R)) : Prop :=
  match P with
  | [] => a = b
  | (t, x) :: P' => a <= t /\ t <= x /\ tagged_partition x b P'
  end.

(* The Riemann sum of [f] over a tagged partition starting at [a]. *)
Fixpoint riemann_sum (f : R -> R) (a : R) (P : list (R * R)) : R :=
  match P with
  | [] => 0
  | (t, x) :: P' => f t * (x - a) + riemann_sum f x P'
  end.

(* Every interval [[x_(i-1), x_i]] lies in [(t_i - d t_i, t_i + d t_i)]. *)
Fixpoint gauge_fine (d : R -> R) (a : R) (P : list (R * R)) : Prop :=
  match P with
  | [] => True
  | (t, x) :: P' => t - d t < a /\ x < t + d t /\ gauge_fine d x P'
  end.

(** ** The Henstock-Kurzweil integral on a compact interval *)

Definition HKint (f : R -> R) (a b I : R) : Prop :=
  forall eps, 0 < eps -> exists d : R -> R, (forall x, 0 < d x) /\
    forall P, tagged_partition a b P -> gauge_fine d a P -> Rabs (riemann_sum f a P - I) < eps.

Definition HKintegrable (f : R -> R) (a b : R) : Prop := exists I, HKint f a b I.

(* The value of the integral on [[a, b]]; it is unique for [a <= b]. *)
Definition HKval (f : R -> R) (a b : R) : R := R_iota (HKint f a b).

(** ** Lebesgue integrability and the Bochner integral on the real line *)

Definition Integrable (f : R -> R) : Prop :=
  (forall a b, a <= b -> HKintegrable f a b) /\
  (forall a b, a <= b -> HKintegrable (fun x => Rabs (f x)) a b) /\
  (exists M, forall a b I, a <= b -> HKint (fun x => Rabs (f x)) a b I -> I <= M).

Definition integral (f : R -> R) : R :=
  if pdec (Integrable f) then R_iota (Un_cv (fun n => HKval f (- INR n) (INR n))) else 0.

Definition indicator (S : R -> Prop) (f : R -> R) (x : R) : R :=
  if pdec (S x) then f x else 0.

Definition IntegrableOn (f : R -> R) (S : R -> Prop) : Prop := Integrable (indicator S f).

Definition set_integral (S : R -> Prop) (f : R -> R) : R := integral (indicator S f).

(** ** The Hilbert principal value (PDE.Analysis.Fourier.HilbertTransform.PrincipalValue) *)

(* [hilbertTruncation f x eps = π⁻¹ * ∫ t in {t | eps < |t|}, f (x - t) / t]. *)
Definition hilbertTruncation (f : R -> R) (x eps : R) : R :=
  / PI * set_integral (fun t => eps < Rabs t) (fun t => f (x - t) / t).

(* The principal value exists and equals [h]: the tails are integrable and the truncations
   tend to [h] as [eps] tends to 0 from above ([Tendsto (hilbertTruncation f x) (𝓝[>] 0)
   (𝓝 h)]). *)
Definition HasHilbertPV (f : R -> R) (x h : R) : Prop :=
  (forall eps, 0 < eps -> IntegrableOn (fun t => f (x - t) / t) (fun t => eps < Rabs t)) /\
  (forall eta, 0 < eta -> exists delta, 0 < delta /\
     forall eps, 0 < eps -> eps < delta -> Rabs (hilbertTruncation f x eps - h) < eta).

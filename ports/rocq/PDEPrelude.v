(* Lean and Mathlib conventions that the BlowupZoo statements use: real powers, total
   derivatives, differentiability on R * R, sets of reals, greatest elements and the limit
   along times approaching T from below. *)
From Stdlib Require Import Reals Lra.
From PDEPort Require Import PDEBase.
Open Scope R_scope.

(* Mathlib's Real.rpow x y, the real part of the complex power: exp (log x * y) for x > 0;
   for x = 0, 1 if y = 0 and 0 otherwise; for x < 0, exp (log |x| * y) * cos (y * pi). *)
Definition rpow (x y : R) : R :=
  if Req_dec_T x 0 then (if Req_dec_T y 0 then 1 else 0)
  else if Rlt_dec 0 x then exp (ln x * y)
  else exp (ln (- x) * y) * cos (y * PI).

(* Mathlib's HasDerivAt f f' x for f : R -> R. *)
Definition HasDerivAt (f : R -> R) (f' x : R) : Prop := derivable_pt_lim f x f'.

(* Mathlib's DifferentiableAt R f x for f : R -> R. *)
Definition DifferentiableAt (f : R -> R) (x : R) : Prop := exists f', HasDerivAt f f' x.

(* Mathlib's deriv f x: the derivative where f is differentiable, 0 elsewhere. *)
Definition deriv (f : R -> R) (x : R) : R := R_iota (fun l => HasDerivAt f l x).

Lemma HasDerivAt_deriv (f : R -> R) (f' x : R) : HasDerivAt f f' x -> deriv f x = f'.
Proof.
  intro H; apply R_iota_spec; [exact H |].
  intros l Hl; exact (uniqueness_limite f x l f' Hl H).
Qed.

Lemma deriv_of_not_differentiable (f : R -> R) (x : R) :
  ~ DifferentiableAt f x -> deriv f x = 0.
Proof.
  intro H; apply R_iota_empty; intros l Hl; apply H; exists l; exact Hl.
Qed.

(* Function.uncurry for functions of space and time. *)
Definition uncurry (F : R -> R -> R) (p : R * R) : R := F (fst p) (snd p).

(* Mathlib's HasFDerivAt G L p for G : R * R -> R and the linear map L (h, k) = a h + b k,
   with the sup norm max |h| |k| of R * R. Every linear map R * R -> R has this form. *)
Definition HasFDerivAt2 (G : R * R -> R) (a b : R) (p : R * R) : Prop :=
  forall eps, 0 < eps -> exists delta, 0 < delta /\
    forall h k, Rmax (Rabs h) (Rabs k) < delta ->
      Rabs (G (fst p + h, snd p + k) - G p - (a * h + b * k)) <=
        eps * Rmax (Rabs h) (Rabs k).

(* Mathlib's DifferentiableAt R G p for G : R * R -> R. *)
Definition DifferentiableAt2 (G : R * R -> R) (p : R * R) : Prop :=
  exists a b, HasFDerivAt2 G a b p.

(* Sets of reals as predicates, as Set R in Lean. *)
Definition Ico (a b : R) : R -> Prop := fun t => a <= t < b.
Definition Iio (b : R) : R -> Prop := fun t => t < b.

(* Set.range f. *)
Definition range {A : Type} (f : A -> R) : R -> Prop := fun y => exists x, f x = y.

(* IsGreatest s a: a belongs to s and bounds s from above. *)
Definition IsGreatest (s : R -> Prop) (a : R) : Prop := s a /\ (forall b, s b -> b <= a).

(* Tendsto f (nhdsWithin T (Iio T)) atTop: for every M, f >= M on some interval (l, T). *)
Definition TendstoAtTopLeft (f : R -> R) (T : R) : Prop :=
  forall M, exists l, l < T /\ forall t, l < t < T -> M <= f t.

(* Facts about rpow. *)

Lemma rpow_of_pos (x y : R) : 0 < x -> rpow x y = exp (ln x * y).
Proof.
  intro Hx; unfold rpow.
  destruct (Req_dec_T x 0) as [E | _]; [lra |].
  destruct (Rlt_dec 0 x) as [_ | N]; [reflexivity | lra].
Qed.

Lemma rpow_pos (x y : R) : 0 < x -> 0 < rpow x y.
Proof. intro Hx; rewrite rpow_of_pos by exact Hx; apply exp_pos. Qed.

Lemma rpow_neg_one (x : R) : rpow x (-1) = / x.
Proof.
  unfold rpow.
  destruct (Req_dec_T x 0) as [E | Ex].
  - subst; destruct (Req_dec_T (-1) 0) as [E | _]; [lra | rewrite Rinv_0; reflexivity].
  - destruct (Rlt_dec 0 x) as [P | N].
    + replace (ln x * -1) with (- ln x) by ring.
      rewrite exp_Ropp, exp_ln by exact P; reflexivity.
    + assert (Hn : 0 < - x) by lra.
      replace (ln (- x) * -1) with (- ln (- x)) by ring.
      replace (-1 * PI) with (- PI) by ring.
      rewrite exp_Ropp, exp_ln by exact Hn.
      rewrite cos_neg, cos_PI.
      rewrite Rinv_opp; ring.
Qed.

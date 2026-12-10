(** * Explicit blowup of the vortex stretching model (level 3)

    Source: Stretching/Blowup.lean of BlowupZoo ([Stretching.isClassicalSolutionOn],
    [Stretching.blowup]). The model [w_t = (H w) w] is the member [a = 0] of the De Gregorio
    family [w_t + a u w_x = u_x w], [u_x = H w], with [H] the Hilbert transform as the
    L^2 Fourier multiplier [-i sgn ξ] ([PDEFourier.hilbertTransform]). For [A > 0] and [c > 0]
    the fields [Stretching.fields A c] (StretchingFields.v), with the height
    [b = c - A t / 2], the vorticity [-A x / (x^2 + b^2)] and the velocity [A arctan (x / b)],
    are a classical solution on [[0, T)], [T = 2 c / A]:

    - the regularity and the transport equation are [Stretching.hasClassicalRegularityOn] and
      [Stretching.satisfiesTransportEquationOn];
    - the Biot-Savart relation [u_x = H w] is [Stretching.isHilbertPair] (BlowupPairs.v), from
      the Poisson kernel pair of PDEPoisson.v.

    The maximum of [|w|] is [w(t) = A / (2 b)], the level-0 solution
    [odeSolution 2 (A / (2 c))], and the velocity gradient at the origin is [2 w(t)]; [w] tends
    to infinity at [T], the blowup time of level 0. *)

From Stdlib Require Import Reals Lra.
From PDEPort Require Import PDEPrelude NonlinearHeat DeGregorioFields StretchingFields.
From PDEPort Require Import PDEFourier DeGregorioModel BlowupPairs.
Local Open Scope R_scope.

Module Stretching.

(* Stretching.isClassicalSolutionOn *)
Theorem isClassicalSolutionOn (A c : R) : 0 < A ->
  DeGregorio.IsClassicalSolutionOn 0 (Stretching.fields A c) (Ico 0 (2 * c / A)).
Proof.
  intro hA. constructor.
  - exact (Stretching.hasClassicalRegularityOn A c hA).
  - exact (Stretching.satisfiesTransportEquationOn A c hA).
  - intros t [_ ht]. exact (Stretching.isHilbertPair A c t (Stretching.height_pos A c t hA ht)).
Qed.

(* Stretching.blowup *)
Theorem blowup (A c : R) : 0 < A -> 0 < c ->
  let T := 2 * c / A in
  let w := odeSolution 2 (A / (2 * c)) in
  DeGregorio.IsClassicalSolutionOn 0 (Stretching.fields A c) (Ico 0 T) /\
  (forall x, DeGregorio.vorticity (Stretching.fields A c) x 0 = - (A * x) / (x ^ 2 + c ^ 2)) /\
  (forall t, DeGregorio.velocity (Stretching.fields A c) 0 t = 0) /\
  (forall x t, Rabs (DeGregorio.velocity (Stretching.fields A c) x t) <= A * (PI / 2)) /\
  (forall t, Ico 0 T t ->
    IsGreatest (range (fun x => Rabs (DeGregorio.vorticity (Stretching.fields A c) x t))) (w t) /\
    deriv (fun x => DeGregorio.velocity (Stretching.fields A c) x t) 0 = 2 * w t) /\
  T = odeBlowUpTime 2 (A / (2 * c)) /\ TendstoAtTopLeft w T.
Proof.
  intros hA hc T w.
  assert (hT : T = odeBlowUpTime 2 (A / (2 * c))).
  { rewrite odeBlowUpTime_two, Rinv_div. reflexivity. }
  split; [exact (isClassicalSolutionOn A c hA) |].
  split; [intro x; exact (Stretching.vorticity_zero A c x) |].
  split; [intro t; exact (Stretching.velocity_zero A c t) |].
  split; [intros x t; exact (Stretching.abs_velocity_le A c x t hA) |].
  split; [| split; [exact hT |]].
  - intros t [_ ht].
    pose proof (Stretching.height_pos A c t hA ht) as hb.
    change (odeSolution 2 (A / (2 * c)) t) with (w t).
    unfold w. rewrite (Stretching.solution_two_eq A c hA hc t).
    split; [exact (Stretching.isGreatest_abs_vorticity A c t hb hA) |].
    change (deriv (fun x => Stretching.velocity A c x t) 0 =
      2 * (A / (2 * Stretching.height A c t))).
    rewrite (HasDerivAt_deriv _ _ _ (Stretching.hasDerivAt_velocity A c 0 t hb)).
    field. lra.
  - rewrite hT. exact (tendsto_odeSolution 2 (A / (2 * c)) ltac:(lra)).
Qed.

End Stretching.

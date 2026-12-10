(** * Explicit blowup of the generalized Constantin-Lax-Majda model with a = 1 / 2 (level 3.5)

    Source: GeneralizedCLM/Blowup.lean of BlowupZoo ([GeneralizedCLM.isClassicalSolutionOn],
    [GeneralizedCLM.isClassicalSolutionOn_translate], [GeneralizedCLM.blowup]). The model
    [w_t + u w_x / 2 = u_x w], [u_x = H w] is the member [a = 1 / 2] of the De Gregorio family,
    with [H] the Hilbert transform as the L^2 Fourier multiplier [-i sgn ξ]
    ([PDEFourier.hilbertTransform]). For [K > 0] the fields [GeneralizedCLM.fields K b0]
    (GeneralizedCLMFields.v), with the height [b = (b0^3 - 3 K t / 8) ^ (1 / 3)], the vorticity
    [-2 K x / (x^2 + b^2)^2] and the velocity [K x / (b (x^2 + b^2))], are a classical solution
    at all times before [T = 8 b0^3 / (3 K)], and so are their translates by every [x0]:

    - the regularity and the transport equation are [GeneralizedCLM.hasClassicalRegularityOn]
      and [GeneralizedCLM.satisfiesTransportEquationOn];
    - the Biot-Savart relation [u_x = H w] is [GeneralizedCLM.isHilbertPair] (BlowupPairs.v),
      from the derivative of the Poisson kernel pair of PDEPoisson.v;
    - translations in space preserve classical solutions
      ([DeGregorio.IsClassicalSolutionOn_translate], DeGregorioModel.v).

    For [b0 > 0] the main theorem adds the datum at time 0, the principal-value form of
    [u_x = H w] at every point ([GeneralizedCLM.hasHilbertPV_translate]), the maximum
    [sqrt 3 w(t)] of [|w|], the velocity gradient [8 / 3 w(t)] at [x0], the kinetic energy
    [4 π K / 3 w(t)] (GeneralizedCLMEnergy.v) and the self-similar form of the vorticity, where
    [w = odeSolution 2 (3 K / (8 b0^3))] is the level-0 solution, which tends to infinity at
    [T]. *)

From Stdlib Require Import Reals Lra.
From PDEPort Require Import PDEPrelude PDECalculus NonlinearHeat PDEIntegral DeGregorioFields.
From PDEPort Require Import GeneralizedCLMFields DeGregorioModel BlowupPairs GeneralizedCLMEnergy.
Local Open Scope R_scope.

(* Translating the variable does not change the range (used for the maximum of |w|). *)
Lemma IsGreatest_range_comp_sub (f : R -> R) (x0 a : R) :
  IsGreatest (range f) a -> IsGreatest (range (fun x => f (x - x0))) a.
Proof.
  intros [[x Hx] Hub]; split.
  - exists (x + x0). replace (x + x0 - x0) with x by ring. exact Hx.
  - intros v [x' <-]. apply Hub. exists (x' - x0). reflexivity.
Qed.

Module GeneralizedCLM.

(* GeneralizedCLM.isClassicalSolutionOn *)
Theorem isClassicalSolutionOn (K b0 : R) : 0 < K ->
  DeGregorio.IsClassicalSolutionOn (1 / 2) (GeneralizedCLM.fields K b0)
    (Iio (8 * b0 ^ 3 / (3 * K))).
Proof.
  intro hK. constructor.
  - exact (GeneralizedCLM.hasClassicalRegularityOn K b0 hK).
  - exact (GeneralizedCLM.satisfiesTransportEquationOn K b0 hK).
  - intros t ht.
    exact (GeneralizedCLM.isHilbertPair K b0 t
      (GeneralizedCLM.height_pos K b0 t (GeneralizedCLM.cube_pos K b0 t hK ht))).
Qed.

(* GeneralizedCLM.isClassicalSolutionOn_translate *)
Theorem isClassicalSolutionOn_translate (K b0 : R) : 0 < K -> forall x0 : R,
  DeGregorio.IsClassicalSolutionOn (1 / 2) (DeGregorio.translate (GeneralizedCLM.fields K b0) x0)
    (Iio (8 * b0 ^ 3 / (3 * K))).
Proof.
  intros hK x0.
  exact (DeGregorio.IsClassicalSolutionOn_translate _ _ _ (isClassicalSolutionOn K b0 hK) x0).
Qed.

(* GeneralizedCLM.blowup *)
Theorem blowup (K b0 : R) : 0 < K -> 0 < b0 -> forall x0 : R,
  let T := 8 * b0 ^ 3 / (3 * K) in
  let w := odeSolution 2 (3 * K / (8 * b0 ^ 3)) in
  let F := DeGregorio.translate (GeneralizedCLM.fields K b0) x0 in
  DeGregorio.IsClassicalSolutionOn (1 / 2) F (Iio T) /\
  (forall x, DeGregorio.vorticity F x 0 = - (2 * K * (x - x0)) / ((x - x0) ^ 2 + b0 ^ 2) ^ 2) /\
  (forall t, DeGregorio.velocity F x0 t = 0) /\
  (forall t, t < T ->
    (forall x, HasHilbertPV (fun y => DeGregorio.vorticity F y t) x
      (deriv (fun y => DeGregorio.velocity F y t) x)) /\
    IsGreatest (range (fun x => Rabs (DeGregorio.vorticity F x t))) (sqrt 3 * w t) /\
    deriv (fun x => DeGregorio.velocity F x t) x0 = 8 / 3 * w t /\
    Integrable (fun x => DeGregorio.velocity F x t ^ 2) /\
    integral (fun x => DeGregorio.velocity F x t ^ 2) = 4 * PI * K / 3 * w t /\
    (forall x, DeGregorio.vorticity F x t =
      / (T - t) * GeneralizedCLM.profile K ((x - x0) / rpow (T - t) (1 / 3)))) /\
  T = odeBlowUpTime 2 (3 * K / (8 * b0 ^ 3)) /\ TendstoAtTopLeft w T.
Proof.
  intros hK hb0 x0 T w F.
  assert (hT : T = odeBlowUpTime 2 (3 * K / (8 * b0 ^ 3))).
  { rewrite odeBlowUpTime_two, Rinv_div. reflexivity. }
  split; [exact (isClassicalSolutionOn_translate K b0 hK x0) |].
  split.
  { intro x. exact (GeneralizedCLM.vorticity_zero K b0 (x - x0) hb0). }
  split.
  { intro t. change (GeneralizedCLM.velocity K b0 (x0 - x0) t = 0).
    rewrite Rminus_diag. exact (GeneralizedCLM.velocity_zero K b0 t). }
  split; [| split; [exact hT |]].
  - intros t ht.
    pose proof (GeneralizedCLM.cube_pos K b0 t hK ht) as hc.
    pose proof (GeneralizedCLM.height_pos K b0 t hc) as hb.
    assert (hw : w t = 3 * K / (8 * GeneralizedCLM.height K b0 t ^ 3))
      by exact (GeneralizedCLM.solution_two_eq K b0 t hK hc).
    destruct (GeneralizedCLM.integral_sq_velocity_translate K b0 t x0 hb) as [hI hE].
    split; [exact (GeneralizedCLM.hasHilbertPV_translate K b0 t hK x0 ht) |].
    split.
    { rewrite hw.
      exact (IsGreatest_range_comp_sub (fun x => Rabs (GeneralizedCLM.vorticity K b0 x t)) x0 _
        (GeneralizedCLM.isGreatest_abs_vorticity K b0 t hK hb)). }
    split.
    { change (deriv (fun x => GeneralizedCLM.velocity K b0 (x - x0) t) x0 = 8 / 3 * w t).
      rewrite (deriv_comp_sub_const (fun x => GeneralizedCLM.velocity K b0 x t) x0 x0).
      rewrite Rminus_diag.
      rewrite (HasDerivAt_deriv _ _ _ (GeneralizedCLM.hasDerivAt_velocity K b0 0 t hb)).
      rewrite hw. field. lra. }
    split; [exact hI |].
    split.
    { change (integral (fun x => GeneralizedCLM.velocity K b0 (x - x0) t ^ 2) =
        4 * PI * K / 3 * w t).
      rewrite hE, hw. field. lra. }
    intro x. exact (GeneralizedCLM.vorticity_eq_profile K b0 (x - x0) t hK ht).
  - rewrite hT. exact (tendsto_odeSolution 2 (3 * K / (8 * b0 ^ 3)) ltac:(lra)).
Qed.

End GeneralizedCLM.

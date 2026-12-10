(** * The velocity gradient is the Hilbert transform of the vorticity

    Source: Stretching/Blowup.lean ([Stretching.isHilbertPair]) and GeneralizedCLM/Blowup.lean
    ([GeneralizedCLM.isHilbertPair]) of BlowupZoo. Both come from the Poisson kernel pairs of
    [PDEPoisson], as in the source:

    - the stretching vorticity [-A x / (x^2 + b^2)] and velocity gradient [A b / (x^2 + b^2)]
      are [-A] times the rotated Poisson pair [(x / (b^2 + x^2), - b / (b^2 + x^2))];
    - the generalized CLM vorticity and velocity gradient are [K / b] times the derivative
      pair [(-2 b x / (b^2 + x^2)^2, (b^2 - x^2) / (b^2 + x^2)^2)]. *)

From Stdlib Require Import Reals Lra FunctionalExtensionality.
From PDEPort Require Import PDEPrelude StretchingFields GeneralizedCLMFields.
From PDEPort Require Import PDEFourier PDEHilbertPair PDEPoisson.
Local Open Scope R_scope.

Module Stretching.

(* Stretching.isHilbertPair *)
Theorem isHilbertPair (A c t : R) : 0 < Stretching.height A c t ->
  IsHilbertPair (fun x => Stretching.vorticity A c x t)
    (deriv (fun x => Stretching.velocity A c x t)).
Proof.
  intro hb.
  pose proof (IsHilbertPair_const_mul (- A) _ _
    (IsHilbertPair_rotate _ _ (isHilbertPair_poisson _ hb))) as H.
  replace (deriv (fun x => Stretching.velocity A c x t)) with
    (fun x => - A * - (Stretching.height A c t /
      (Stretching.height A c t ^ 2 + x ^ 2))).
  - replace (fun x => Stretching.vorticity A c x t) with
      (fun x => - A * (x / (Stretching.height A c t ^ 2 + x ^ 2))).
    + exact H.
    + apply functional_extensionality. intro x. unfold Stretching.vorticity.
      pose proof (Stretching.sq_add_sq_pos x _ hb). field. lra.
  - apply functional_extensionality. intro x.
    rewrite (HasDerivAt_deriv _ _ x (Stretching.hasDerivAt_velocity A c x t hb)).
    pose proof (Stretching.sq_add_sq_pos x _ hb). field. lra.
Qed.

End Stretching.

Module GeneralizedCLM.

(* GeneralizedCLM.isHilbertPair *)
Theorem isHilbertPair (K b0 t : R) : 0 < GeneralizedCLM.height K b0 t ->
  IsHilbertPair (fun x => GeneralizedCLM.vorticity K b0 x t)
    (deriv (fun x => GeneralizedCLM.velocity K b0 x t)).
Proof.
  intro hb.
  rewrite (GeneralizedCLM.vorticity_eq_deriv_poisson K b0 t hb).
  replace (deriv (fun x => GeneralizedCLM.velocity K b0 x t)) with
    (fun x => K / GeneralizedCLM.height K b0 t *
      ((GeneralizedCLM.height K b0 t ^ 2 - x ^ 2) /
        (GeneralizedCLM.height K b0 t ^ 2 + x ^ 2) ^ 2)).
  - exact (IsHilbertPair_const_mul (K / GeneralizedCLM.height K b0 t) _ _
      (isHilbertPair_deriv_poisson _ hb)).
  - apply functional_extensionality. intro x. symmetry. apply HasDerivAt_deriv.
    exact (GeneralizedCLM.hasDerivAt_velocity K b0 x t hb).
Qed.

End GeneralizedCLM.

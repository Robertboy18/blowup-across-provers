(* The principal value of the Hilbert transform and the kinetic energy of the explicit solution
   of the generalized Constantin-Lax-Majda model (BlowupZoo, GeneralizedCLM/Blowup.lean): the
   velocity gradient is the principal value of the vorticity, also for the translated fields,
   and the integral of the squared velocity is pi K^2 / (2 b^3), also after a translation. *)
From Stdlib Require Import Reals Lra FunctionalExtensionality.
From PDEPort Require Import PDEIntegral PDEPrelude PDECalculus DeGregorioFields
  GeneralizedCLMFields PDEIntegralFacts PDEPrincipalValue DeGregorioModel.
Open Scope R_scope.

Module GeneralizedCLM.

Import PDEPort.GeneralizedCLMFields.GeneralizedCLM.

(* Where the height is positive, the velocity gradient is the principal value of the Hilbert
   transform of the vorticity at every point (GeneralizedCLM.hasHilbertPV). *)
Theorem hasHilbertPV (K b0 t : R) :
  0 < height K b0 t ->
  forall x, HasHilbertPV (fun y => vorticity K b0 y t) x (deriv (fun y => velocity K b0 y t) x).
Proof.
  intros hb x.
  rewrite (vorticity_eq_deriv_poisson K b0 t hb).
  rewrite (HasDerivAt_deriv _ _ _ (hasDerivAt_velocity K b0 x t hb)).
  apply HasHilbertPV_const_mul, hasHilbertPV_deriv_poisson; exact hb.
Qed.

(* The velocity is K / b times the conjugate Poisson kernel x / (b^2 + x^2). *)
Lemma velocity_eq_conjugate_poisson (K b0 x t : R) :
  0 < height K b0 t ->
  velocity K b0 x t = K / height K b0 t * (x / (height K b0 t ^ 2 + x ^ 2)).
Proof.
  intros hb; unfold velocity.
  pose proof (sq_add_sq_pos x (height K b0 t) hb).
  field; repeat split; lra.
Qed.

(* The squared velocity translated by x0 is integrable, with integral pi K^2 / (2 b^3). *)
Lemma integral_sq_velocity_translate (K b0 t x0 : R) :
  0 < height K b0 t ->
  Integrable (fun x => velocity K b0 (x - x0) t ^ 2) /\
  integral (fun x => velocity K b0 (x - x0) t ^ 2) = PI * K ^ 2 / (2 * height K b0 t ^ 3).
Proof.
  intros hb.
  destruct (integral_sq_shift (height K b0 t) x0 hb) as [Hi Hv].
  replace (fun x => velocity K b0 (x - x0) t ^ 2) with
    (fun x => (K / height K b0 t) ^ 2 *
      ((x - x0) / (height K b0 t ^ 2 + (x - x0) ^ 2)) ^ 2).
  - split.
    + apply Integrable_const_mul; exact Hi.
    + rewrite integral_const_mul by exact Hi; rewrite Hv; field; lra.
  - apply functional_extensionality; intros x.
    rewrite velocity_eq_conjugate_poisson by exact hb; ring.
Qed.

(* The squared velocity is integrable, with integral pi K^2 / (2 b^3), where the height b is
   positive (GeneralizedCLM.integral_sq_velocity). *)
Theorem integral_sq_velocity (K b0 t : R) :
  0 < height K b0 t ->
  Integrable (fun x => velocity K b0 x t ^ 2) /\
  integral (fun x => velocity K b0 x t ^ 2) = PI * K ^ 2 / (2 * height K b0 t ^ 3).
Proof.
  intros hb.
  replace (fun x => velocity K b0 x t ^ 2) with (fun x => velocity K b0 (x - 0) t ^ 2)
    by (apply functional_extensionality; intros x; rewrite Rminus_0_r; reflexivity).
  exact (integral_sq_velocity_translate K b0 t 0 hb).
Qed.

(* Before 8 b0^3 / (3 K), the velocity gradient of the translated fields is the principal value
   of their vorticity at every point (GeneralizedCLM.hasHilbertPV_translate). *)
Theorem hasHilbertPV_translate (K b0 t : R) :
  0 < K -> forall x0, t < 8 * b0 ^ 3 / (3 * K) ->
  forall x,
    HasHilbertPV (fun y => DeGregorio.vorticity (DeGregorio.translate (fields K b0) x0) y t) x
      (deriv (fun y => DeGregorio.velocity (DeGregorio.translate (fields K b0) x0) y t) x).
Proof.
  intros hK x0 ht x.
  apply DeGregorio.Fields_hasHilbertPV_translate.
  exact (hasHilbertPV K b0 t (height_pos K b0 t (cube_pos K b0 t hK ht)) (x - x0)).
Qed.

End GeneralizedCLM.

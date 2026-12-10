(* The Biot-Savart relation u_x = H w, classical solutions of the generalized De Gregorio
   equation w_t + a u w_x = u_x w and their translations in space (PDE/Fluid/DeGregorio/Model.lean
   and Translation.lean of LeanPDE). The fields, their regularity, the transport equation and
   the translated fields are in DeGregorioFields.v. *)
From Stdlib Require Import Reals Lra FunctionalExtensionality.
From PDEPort Require Import PDEIntegral PDEPrelude PDECalculus PDEFourier PDEHilbertPair
  DeGregorioFields.
Open Scope R_scope.

(* The principal value at x of the translate f (. - a) is the principal value of f at x - a. *)
Lemma HasHilbertPV_comp_sub (f : R -> R) (a x h : R) :
  HasHilbertPV f (x - a) h -> HasHilbertPV (fun y => f (y - a)) x h.
Proof.
  unfold HasHilbertPV, hilbertTruncation; cbv beta.
  replace (fun t => f (x - t - a) / t) with (fun t => f (x - a - t) / t);
    [exact (fun H => H) |].
  apply functional_extensionality; intros t.
  replace (x - t - a) with (x - a - t) by ring; reflexivity.
Qed.

Module DeGregorio.

Import PDEPort.DeGregorioFields.DeGregorio.

(* The real velocity derivative represents H w, with multiplier -i sgn xi, at each admitted
   time. *)
Definition SatisfiesBiotSavartOn (fields : Fields) (times : R -> Prop) : Prop :=
  forall t, times t ->
    IsHilbertPair (fun x => vorticity fields x t) (deriv (fun x => velocity fields x t)).

(* A classical solution of the generalized De Gregorio equation in the real-line L^2
   formulation: regularity, transport and Biot-Savart. *)
Record IsClassicalSolutionOn (a : R) (fields : Fields) (times : R -> Prop) : Prop := {
  regularity : HasClassicalRegularityOn fields times;
  transport : SatisfiesTransportEquationOn a fields times;
  biotSavart : SatisfiesBiotSavartOn fields times }.

(* The equation is invariant under translations in space (IsClassicalSolutionOn.translate). *)
Theorem IsClassicalSolutionOn_translate (a : R) (fields : Fields) (times : R -> Prop) :
  IsClassicalSolutionOn a fields times ->
  forall x0, IsClassicalSolutionOn a (translate fields x0) times.
Proof.
  intros [[Hw Hu] Htr Hbs] x0; split; [split | |].
  - intros x t ht.
    exact (DifferentiableAt2_comp_sub_fst (uncurry (vorticity fields)) x0 x t
      (Hw (x - x0) t ht)).
  - intros x t ht.
    change (DifferentiableAt (fun y => velocity fields (y - x0) t) x).
    destruct (Hu (x - x0) t ht) as [l Hl].
    exists l; exact (HasDerivAt_comp_sub_const (fun y => velocity fields y t) x0 l x Hl).
  - intros x t ht.
    change (deriv (vorticity fields (x - x0)) t +
        a * velocity fields (x - x0) t * deriv (fun y => vorticity fields (y - x0) t) x =
      deriv (fun y => velocity fields (y - x0) t) x * vorticity fields (x - x0) t).
    pose proof (deriv_comp_sub_const (fun y => vorticity fields y t) x0 x) as Ew.
    pose proof (deriv_comp_sub_const (fun y => velocity fields y t) x0 x) as Eu.
    cbv beta in Ew, Eu; rewrite Ew, Eu.
    exact (Htr (x - x0) t ht).
  - intros t ht.
    change (IsHilbertPair (fun x => vorticity fields (x - x0) t)
      (deriv (fun x => velocity fields (x - x0) t))).
    replace (deriv (fun x => velocity fields (x - x0) t)) with
      (fun x => deriv (fun y => velocity fields y t) (x - x0)).
    + exact (IsHilbertPair_translate _ _ x0 (Hbs t ht)).
    + apply functional_extensionality; intros x.
      symmetry; exact (deriv_comp_sub_const (fun y => velocity fields y t) x0 x).
Qed.

(* Translation of the pointwise Hilbert relation (Fields.hasHilbertPV_translate). *)
Theorem Fields_hasHilbertPV_translate (fields : Fields) (x0 x t : R) :
  HasHilbertPV (fun y => vorticity fields y t) (x - x0)
    (deriv (fun y => velocity fields y t) (x - x0)) ->
  HasHilbertPV (fun y => vorticity (translate fields x0) y t) x
    (deriv (fun y => velocity (translate fields x0) y t) x).
Proof.
  intros H.
  change (HasHilbertPV (fun y => vorticity fields (y - x0) t) x
    (deriv (fun y => velocity fields (y - x0) t) x)).
  pose proof (deriv_comp_sub_const (fun y => velocity fields y t) x0 x) as Eu.
  cbv beta in Eu; rewrite Eu.
  exact (HasHilbertPV_comp_sub (fun y => vorticity fields y t) x0 x _ H).
Qed.

End DeGregorio.

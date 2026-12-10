(* The fields of the generalized De Gregorio equation w_t + a u w_x = u_x w on the real line, the
   classical regularity of a solution, the transport equation and translations in space
   (PDE/Fluid/DeGregorio/Model.lean and Translation.lean of LeanPDE). The Biot-Savart relation
   u_x = H w and classical solutions are in DeGregorioModel.v. *)
From Stdlib Require Import Reals Lra.
From PDEPort Require Import PDEPrelude.
Open Scope R_scope.

Module DeGregorio.

(* Real vorticity and velocity, with arguments ordered as space then time. *)
Record Fields : Type := mkFields {
  vorticity : R -> R -> R;
  velocity : R -> R -> R }.

(* Differentiability required by the classical equation: joint differentiability of the
   vorticity and spatial differentiability of the velocity at every admitted spacetime point. *)
Record HasClassicalRegularityOn (fields : Fields) (times : R -> Prop) : Prop := {
  vorticity_differentiableAt : forall x t, times t ->
    DifferentiableAt2 (uncurry (vorticity fields)) (x, t);
  velocity_differentiableAt : forall x t, times t ->
    DifferentiableAt (fun y => velocity fields y t) x }.

(* The generalized vorticity transport equation, with total derivatives. *)
Definition SatisfiesTransportEquationOn (a : R) (fields : Fields) (times : R -> Prop) : Prop :=
  forall x t, times t ->
    deriv (vorticity fields x) t +
      a * velocity fields x t * deriv (fun y => vorticity fields y t) x =
    deriv (fun y => velocity fields y t) x * vorticity fields x t.

(* The fields translated in space by x0 (Fields.translate). *)
Definition translate (fields : Fields) (x0 : R) : Fields :=
  mkFields (fun x t => vorticity fields (x - x0) t) (fun x t => velocity fields (x - x0) t).

End DeGregorio.

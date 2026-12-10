(* ========================================================================= *)
(* The generalized De Gregorio equation w_t + a u w_x = u_x w, u_x = H w, on *)
(* the real line.                                                            *)
(*                                                                           *)
(* Ports of LeanPDE's DeGregorio.Fields, HasClassicalRegularityOn,           *)
(* SatisfiesTransportEquationOn, SatisfiesBiotSavartOn and                   *)
(* IsClassicalSolutionOn (PDE/Fluid/DeGregorio/Model.lean) and of            *)
(* Fields.translate (PDE/Fluid/DeGregorio/Translation.lean). Fields take the *)
(* spatial variable before time. deriv is lderiv and DifferentiableAt is     *)
(* frechet_differentiable_at / differentiable (PDECalculusScript.sml); the   *)
(* Hilbert pair is is_hilbert_pair (PDEFourierL2Script.sml).                 *)
(* ========================================================================= *)

open HolKernel Parse boolLib bossLib;
open realTheory realLib limTheory pairTheory pred_setTheory
     PDECalculusTheory PDEFourierL2Theory;

val _ = new_theory "PDEDeGregorio";

(* DeGregorio.Fields: real vorticity and velocity, space before time.        *)
Datatype:
  dg_fields = <| vorticity : real -> real -> real;
                 velocity : real -> real -> real |>
End

(* DeGregorio.HasClassicalRegularityOn: at every (x, t) with t in times, the *)
(* vorticity is differentiable as a function on R x R (Function.uncurry) and *)
(* the velocity is differentiable in space.                                  *)
Definition has_classical_regularity_on_def:
  has_classical_regularity_on (fs : dg_fields) (times : real -> bool) <=>
    (!x t. t IN times ==>
       frechet_differentiable_at (UNCURRY fs.vorticity) (x, t)) /\
    (!x t. t IN times ==> (\y. fs.velocity y t) differentiable x)
End

(* DeGregorio.SatisfiesTransportEquationOn.                                  *)
Definition satisfies_transport_equation_on_def:
  satisfies_transport_equation_on (a : real) (fs : dg_fields)
                                  (times : real -> bool) <=>
    !x t. t IN times ==>
      lderiv (fs.vorticity x) t +
        a * fs.velocity x t * lderiv (\y. fs.vorticity y t) x =
      lderiv (\y. fs.velocity y t) x * fs.vorticity x t
End

(* DeGregorio.SatisfiesBiotSavartOn: u_x (., t) is the Hilbert transform of  *)
(* w (., t) in L^2 at each admitted time.                                    *)
Definition satisfies_biot_savart_on_def:
  satisfies_biot_savart_on (fs : dg_fields) (times : real -> bool) <=>
    !t. t IN times ==>
      is_hilbert_pair (\x. fs.vorticity x t) (lderiv (\x. fs.velocity x t))
End

(* DeGregorio.IsClassicalSolutionOn: regularity, transport and Biot-Savart. *)
Definition is_classical_solution_on_def:
  is_classical_solution_on (a : real) (fs : dg_fields)
                           (times : real -> bool) <=>
    has_classical_regularity_on fs times /\
    satisfies_transport_equation_on a fs times /\
    satisfies_biot_savart_on fs times
End

(* DeGregorio.Fields.translate: w (x - x0, t) and u (x - x0, t).             *)
Definition fields_translate_def:
  fields_translate (fs : dg_fields) (x0 : real) =
    <| vorticity := (\x t. fs.vorticity (x - x0) t);
       velocity := (\x t. fs.velocity (x - x0) t) |>
End

Theorem fields_translate_vorticity:
  !fs x0 x t. (fields_translate fs x0).vorticity x t = fs.vorticity (x - x0) t
Proof
  rw[fields_translate_def]
QED

Theorem fields_translate_velocity:
  !fs x0 x t. (fields_translate fs x0).velocity x t = fs.velocity (x - x0) t
Proof
  rw[fields_translate_def]
QED

(* ------------------------------------------------------------------------- *)
(* Translation invariance of regularity and transport (the parts of          *)
(* IsClassicalSolutionOn.translate that do not involve the Hilbert pair).    *)
(* ------------------------------------------------------------------------- *)

Theorem frechet_differentiable_at_translate[local]:
  !f x0 x t. frechet_differentiable_at f (x - x0, t) ==>
             frechet_differentiable_at (\q. f (FST q - x0, SND q)) (x, t)
Proof
  rw[frechet_differentiable_at_def] >>
  qexists_tac `a` >> qexists_tac `b` >> rpt strip_tac >>
  first_x_assum drule >> strip_tac >> qexists_tac `d` >> rw[] >>
  `x + h - x0 = x - x0 + h` by REAL_ARITH_TAC >>
  pop_assum SUBST1_TAC >> first_x_assum irule >> asm_rewrite_tac[]
QED

Theorem has_classical_regularity_on_translate:
  !fs times x0. has_classical_regularity_on fs times ==>
                has_classical_regularity_on (fields_translate fs x0) times
Proof
  rw[has_classical_regularity_on_def] >| [
    `UNCURRY (fields_translate fs x0).vorticity =
     \q. UNCURRY fs.vorticity (FST q - x0, SND q)`
      by rw[FUN_EQ_THM, fields_translate_vorticity, UNCURRY_VAR] >>
    pop_assum SUBST1_TAC >>
    irule frechet_differentiable_at_translate >> rw[],
    rw[fields_translate_velocity] >>
    qspecl_then [`\y. fs.velocity y t`, `x0`, `x`] mp_tac
      differentiable_comp_sub_const >>
    rw[]]
QED

Theorem satisfies_transport_equation_on_translate:
  !a fs times x0. satisfies_transport_equation_on a fs times ==>
                  satisfies_transport_equation_on a (fields_translate fs x0) times
Proof
  rw[satisfies_transport_equation_on_def] >>
  `(fields_translate fs x0).vorticity x = fs.vorticity (x - x0)`
    by rw[FUN_EQ_THM, fields_translate_vorticity] >>
  `(\y. (fields_translate fs x0).vorticity y t) =
   (\y. (\y. fs.vorticity y t) (y - x0))`
    by rw[FUN_EQ_THM, fields_translate_vorticity] >>
  `(\y. (fields_translate fs x0).velocity y t) =
   (\y. (\y. fs.velocity y t) (y - x0))`
    by rw[FUN_EQ_THM, fields_translate_velocity] >>
  asm_rewrite_tac[lderiv_comp_sub_const, fields_translate_vorticity,
                  fields_translate_velocity] >>
  BETA_TAC >> first_x_assum irule >> asm_rewrite_tac[]
QED

val _ = export_theory ();

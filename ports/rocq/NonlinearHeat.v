(* The ODE u' = u ^ p of PDEAtlas (PDE/Solution/Singularity/FiniteTime/NonlinearHeat/
   ConstantBlowUp.lean): its blow-up time, its explicit solution and the blow-up at that time. *)
From Stdlib Require Import Reals Lra.
From PDEPort Require Import PDEPrelude.
Open Scope R_scope.

(* R^n, functions on Fin n. *)
Definition EuclideanSpace (n : nat) : Type := {i : nat | (i < n)%nat} -> R.

(* The spatially constant blow-up candidate ((p - 1) (T - t)) ^ (-1 / (p - 1)) at a point x of
   R^n, which it does not depend on. *)
Definition constantBlowUp (n : nat) (p T : R) (x : EuclideanSpace n) (t : R) : R :=
  rpow ((p - 1) * (T - t)) (-1 / (p - 1)).

(* The blow-up time u0 ^ (1 - p) / (p - 1) of u' = u ^ p from u(0) = u0. *)
Definition odeBlowUpTime (p u0 : R) : R :=
  rpow u0 (1 - p) / (p - 1).

(* The solution ((p - 1) (T - t)) ^ (-1 / (p - 1)) of u' = u ^ p, T = odeBlowUpTime p u0. *)
Definition odeSolution (p u0 t : R) : R :=
  rpow ((p - 1) * (odeBlowUpTime p u0 - t)) (-1 / (p - 1)).

(* At every point the constant profile tends to infinity as t approaches T from below. *)
Theorem tendsto_constantBlowUp_atTop (n : nat) (p : R) (hp : 1 < p) (T : R)
    (x : EuclideanSpace n) :
  TendstoAtTopLeft (fun t => constantBlowUp n p T x t) T.
Proof.
  intro M.
  set (M' := Rmax M 1).
  assert (HM' : 0 < M') by (unfold M'; apply Rlt_le_trans with 1; [lra | apply Rmax_r]).
  set (d := exp (- (p - 1) * ln M') / (p - 1)).
  assert (Hd : 0 < d) by (unfold d; apply Rdiv_lt_0_compat; [apply exp_pos | lra]).
  exists (T - d); split; [lra |].
  intros t [Ht1 Ht2].
  unfold constantBlowUp.
  set (B := (p - 1) * (T - t)).
  assert (HB : 0 < B) by (unfold B; apply Rmult_lt_0_compat; lra).
  assert (HBlt : B < exp (- (p - 1) * ln M')).
  { replace (exp (- (p - 1) * ln M')) with ((p - 1) * d) by (unfold d; field; lra).
    unfold B; apply Rmult_lt_compat_l; lra. }
  assert (Hln : ln B < - (p - 1) * ln M').
  { rewrite <- (ln_exp (- (p - 1) * ln M')); apply ln_increasing; assumption. }
  rewrite rpow_of_pos by exact HB.
  apply Rle_trans with M'; [apply Rmax_l |].
  rewrite <- (exp_ln M') at 1 by exact HM'.
  apply Rlt_le, exp_increasing.
  apply Rmult_lt_reg_l with (p - 1); [lra |].
  replace ((p - 1) * (ln B * (-1 / (p - 1)))) with (- ln B) by (field; lra).
  lra.
Qed.

(* The solution tends to infinity at the blow-up time. *)
Theorem tendsto_odeSolution (p u0 : R) (hp : 1 < p) :
  TendstoAtTopLeft (odeSolution p u0) (odeBlowUpTime p u0).
Proof.
  exact (tendsto_constantBlowUp_atTop 0 p hp (odeBlowUpTime p u0) (fun _ => 0)).
Qed.

(* For p = 2 the blow-up time is u0⁻¹. *)
Theorem odeBlowUpTime_two (u0 : R) : odeBlowUpTime 2 u0 = / u0.
Proof.
  unfold odeBlowUpTime.
  replace (1 - 2) with (-1) by ring.
  replace (2 - 1) with 1 by ring.
  rewrite rpow_neg_one; unfold Rdiv; rewrite Rinv_1; ring.
Qed.

(* For p = 2 the solution is (u0⁻¹ - t)⁻¹. *)
Theorem odeSolution_two (u0 t : R) : odeSolution 2 u0 t = / (/ u0 - t).
Proof.
  unfold odeSolution.
  rewrite odeBlowUpTime_two.
  replace (-1 / (2 - 1)) with (-1) by field.
  rewrite rpow_neg_one; f_equal; ring.
Qed.

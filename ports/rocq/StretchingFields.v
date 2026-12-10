(* The explicit solution of the vortex stretching model w_t = (H w) w (BlowupZoo,
   Stretching/Blowup.lean): the height of the pole, the vorticity and the velocity, their
   derivatives, the classical regularity and the transport equation of the fields, the maximum
   of |w| and the bound on the velocity. The Biot-Savart relation and the main theorem are in
   StretchingBlowup.v. *)
From Stdlib Require Import Reals Lra.
From PDEPort Require Import PDEPrelude PDECalculus NonlinearHeat DeGregorioFields.
Open Scope R_scope.

Module Stretching.

(* The height c - A t / 2 above the real line of the pole of -i A / (x - i (c - A t / 2)). *)
Definition height (A c t : R) : R := c - A * t / 2.

(* The vorticity -A x / (x^2 + b^2), where b is the height. *)
Definition vorticity (A c x t : R) : R := - (A * x) / (x ^ 2 + height A c t ^ 2).

(* The velocity A arctan (x / b), where b is the height. *)
Definition velocity (A c x t : R) : R := A * atan (x / height A c t).

(* The vorticity and the velocity, space before time. *)
Definition fields (A c : R) : DeGregorio.Fields :=
  DeGregorio.mkFields (vorticity A c) (velocity A c).

Lemma height_eq_1 (A c t : R) : height A c t = c - A * t / 2.
Proof. reflexivity. Qed.

Lemma vorticity_eq_1 (A c x t : R) :
  vorticity A c x t = - (A * x) / (x ^ 2 + height A c t ^ 2).
Proof. reflexivity. Qed.

Lemma velocity_eq_1 (A c x t : R) : velocity A c x t = A * atan (x / height A c t).
Proof. reflexivity. Qed.

Lemma fields_eq_1 (A c : R) : fields A c = DeGregorio.mkFields (vorticity A c) (velocity A c).
Proof. reflexivity. Qed.

(* Before 2 c / A the height is positive. *)
Theorem height_pos (A c t : R) : 0 < A -> t < 2 * c / A -> 0 < height A c t.
Proof.
  intros hA ht; unfold height.
  apply Rmult_lt_compat_r with (r := A) in ht; [| exact hA].
  unfold Rdiv in ht; rewrite Rmult_assoc, Rinv_l, Rmult_1_r in ht by lra.
  lra.
Qed.

Lemma sq_add_sq_pos (x b : R) : 0 < b -> 0 < x ^ 2 + b ^ 2.
Proof. intros hb; nra. Qed.

(* The velocity gradient A b / (x^2 + b^2). *)
Theorem hasDerivAt_velocity (A c x t : R) :
  0 < height A c t ->
  HasDerivAt (fun y => velocity A c y t) (A * height A c t / (x ^ 2 + height A c t ^ 2)) x.
Proof.
  intros hb; unfold velocity.
  set (b := height A c t) in *.
  pose proof (sq_add_sq_pos x b hb) as hd.
  pose proof (HasDerivAt_div (fun y => y) (fun _ => b) 1 0 x ltac:(lra) (HasDerivAt_id x)
    (HasDerivAt_const b x)) as H1.
  pose proof (HasDerivAt_const_mul A _ _ x (HasDerivAt_atan _ _ x H1)) as H2.
  eapply HasDerivAt_congr; [| exact H2].
  simpl; field; split; [lra |].
  apply Rgt_not_eq; nra.
Qed.

(* The time derivative -A^2 x b / (x^2 + b^2)^2 of the vorticity. *)
Theorem hasDerivAt_vorticity (A c x t : R) :
  0 < height A c t ->
  HasDerivAt (vorticity A c x)
    (- (A ^ 2 * x * height A c t) / (x ^ 2 + height A c t ^ 2) ^ 2) t.
Proof.
  intros hb.
  assert (Hh : HasDerivAt (height A c) (- (A / 2)) t).
  { unfold height.
    apply HasDerivAt_ext with (fun s => c - A / 2 * s); [intros s; field |].
    apply HasDerivAt_congr with (0 - A / 2 * 1); [ring |].
    apply HasDerivAt_sub; [apply HasDerivAt_const | apply HasDerivAt_const_mul, HasDerivAt_id]. }
  pose proof (HasDerivAt_add (fun _ => x ^ 2) (fun s => height A c s ^ 2) _ _ t
    (HasDerivAt_const _ t) (HasDerivAt_pow (height A c) 2 _ t Hh)) as HD.
  pose proof (sq_add_sq_pos x (height A c t) hb) as hd.
  pose proof (HasDerivAt_div (fun _ => - (A * x)) (fun s => x ^ 2 + height A c s ^ 2) 0 _ t
    ltac:(lra) (HasDerivAt_const _ t) HD) as H.
  unfold vorticity.
  eapply HasDerivAt_congr; [| exact H].
  simpl; field; lra.
Qed.

(* The level-0 solution w = odeSolution 2 (A / (2 c)) is A / (2 b). *)
Theorem solution_two_eq (A c : R) :
  0 < A -> 0 < c -> forall t, odeSolution 2 (A / (2 * c)) t = A / (2 * height A c t).
Proof.
  intros hA hc t.
  rewrite odeSolution_two, Rinv_div; unfold height.
  replace (2 * c / A - t) with (2 * (c - A * t / 2) / A) by (field; lra).
  destruct (Req_dec (c - A * t / 2) 0) as [E | E].
  - rewrite E; unfold Rdiv.
    rewrite !Rmult_0_r, Rmult_0_l, Rinv_0, Rmult_0_r; reflexivity.
  - field; split; lra.
Qed.

(* The maximum of |w(., t)| is A / (2 b), attained at x = b. *)
Theorem isGreatest_abs_vorticity (A c t : R) :
  0 < height A c t -> 0 < A ->
  IsGreatest (range (fun x => Rabs (vorticity A c x t))) (A / (2 * height A c t)).
Proof.
  intros hb hA; unfold vorticity.
  set (b := height A c t) in *.
  split.
  - exists b.
    replace (- (A * b) / (b ^ 2 + b ^ 2)) with (- (A / (2 * b))) by (field; repeat split; nra).
    rewrite Rabs_Ropp, Rabs_pos_eq; [reflexivity |].
    apply Rlt_le, Rdiv_lt_0_compat; lra.
  - intros y [x <-].
    pose proof (sq_add_sq_pos x b hb) as hd.
    unfold Rdiv.
    rewrite Rabs_mult, Rabs_Ropp, Rabs_mult, Rabs_inv, (Rabs_pos_eq A), (Rabs_pos_eq (x ^ 2 + b ^ 2))
      by lra.
    assert (E : A * / (2 * b) - A * Rabs x * / (x ^ 2 + b ^ 2) =
                A * (Rabs x - b) ^ 2 * / (2 * b * (x ^ 2 + b ^ 2))).
    { rewrite <- (pow2_abs x); field; split; [| lra].
      rewrite pow2_abs; lra. }
    assert (P : 0 <= A * (Rabs x - b) ^ 2 * / (2 * b * (x ^ 2 + b ^ 2))).
    { apply Rmult_le_pos; [apply Rmult_le_pos; [lra | apply pow2_ge_0] |].
      apply Rlt_le, Rinv_0_lt_compat, Rmult_lt_0_compat; lra. }
    lra.
Qed.

(* The fields are differentiable where the classical equation needs it, before 2 c / A. *)
Theorem hasClassicalRegularityOn (A c : R) :
  0 < A -> DeGregorio.HasClassicalRegularityOn (fields A c) (Ico 0 (2 * c / A)).
Proof.
  intros hA; split.
  - intros x t [_ ht].
    pose proof (height_pos A c t hA ht) as hb.
    change (DifferentiableAt2
      (fun p => - (A * fst p) / (fst p ^ 2 + (c - A * snd p / 2) ^ 2)) (x, t)).
    apply DifferentiableAt2_div.
    + simpl; apply Rgt_not_eq, (sq_add_sq_pos x (height A c t) hb).
    + apply DifferentiableAt2_neg, DifferentiableAt2_const_mul, DifferentiableAt2_fst.
    + apply DifferentiableAt2_add; apply DifferentiableAt2_pow;
        [apply DifferentiableAt2_fst |].
      apply DifferentiableAt2_sub; [apply DifferentiableAt2_const |].
      apply DifferentiableAt2_div; [simpl; lra | | apply DifferentiableAt2_const].
      apply DifferentiableAt2_const_mul, DifferentiableAt2_snd.
  - intros x t [_ ht].
    exact (HasDerivAt_differentiableAt _ _ _
      (hasDerivAt_velocity A c x t (height_pos A c t hA ht))).
Qed.

(* The transport equation with a = 0, w_t = u_x w, before 2 c / A. *)
Theorem satisfiesTransportEquationOn (A c : R) :
  0 < A -> DeGregorio.SatisfiesTransportEquationOn 0 (fields A c) (Ico 0 (2 * c / A)).
Proof.
  intros hA x t [_ ht].
  pose proof (height_pos A c t hA ht) as hb.
  change (deriv (vorticity A c x) t + 0 * velocity A c x t * deriv (fun y => vorticity A c y t) x =
    deriv (fun y => velocity A c y t) x * vorticity A c x t).
  rewrite (HasDerivAt_deriv _ _ _ (hasDerivAt_vorticity A c x t hb)).
  rewrite (HasDerivAt_deriv _ _ _ (hasDerivAt_velocity A c x t hb)).
  pose proof (sq_add_sq_pos x (height A c t) hb) as hd.
  unfold vorticity; field; lra.
Qed.

(* The initial vorticity -A x / (x^2 + c^2). *)
Theorem vorticity_zero (A c x : R) : vorticity A c x 0 = - (A * x) / (x ^ 2 + c ^ 2).
Proof.
  unfold vorticity, height.
  replace (c - A * 0 / 2) with c by (unfold Rdiv; ring); reflexivity.
Qed.

(* The velocity vanishes at the origin. *)
Theorem velocity_zero (A c t : R) : velocity A c 0 t = 0.
Proof. unfold velocity, Rdiv; rewrite Rmult_0_l, atan_0; ring. Qed.

(* The velocity is bounded by A pi / 2. *)
Theorem abs_velocity_le (A c x t : R) : 0 < A -> Rabs (velocity A c x t) <= A * (PI / 2).
Proof.
  intros hA; unfold velocity.
  rewrite Rabs_mult, (Rabs_pos_eq A) by lra.
  apply Rmult_le_compat_l; [lra |].
  destruct (atan_bound (x / height A c t)) as [H1 H2].
  apply Rabs_le; split; lra.
Qed.

End Stretching.

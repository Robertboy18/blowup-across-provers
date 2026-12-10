(* The explicit solution of the generalized Constantin-Lax-Majda model with a = 1 / 2 (BlowupZoo,
   GeneralizedCLM/Blowup.lean): the height of the double pole, the vorticity, the velocity and
   the self-similar profile, their derivatives, the classical regularity and the transport
   equation of the fields, the maximum of |w|, the level-0 solution and the self-similar form.
   The Biot-Savart relation, the principal value, the kinetic energy and the main theorem are in
   GeneralizedCLMBlowup.v. *)
From Stdlib Require Import Reals Lra FunctionalExtensionality.
From PDEPort Require Import PDEPrelude PDECalculus NonlinearHeat DeGregorioFields.
Open Scope R_scope.

(** ** Real powers with positive base *)

Lemma rpow_mul (x y r : R) : 0 < x -> 0 < y -> rpow (x * y) r = rpow x r * rpow y r.
Proof.
  intros Hx Hy.
  rewrite !rpow_of_pos by (try apply Rmult_lt_0_compat; assumption).
  rewrite ln_mult by assumption.
  rewrite <- exp_plus; f_equal; ring.
Qed.

Lemma rpow_one_third_pow_three (x : R) : 0 < x -> rpow x (1 / 3) ^ 3 = x.
Proof.
  intros Hx; rewrite rpow_of_pos by exact Hx.
  replace (exp (ln x * (1 / 3)) ^ 3) with
    (exp (ln x * (1 / 3)) * exp (ln x * (1 / 3)) * exp (ln x * (1 / 3))) by ring.
  rewrite <- !exp_plus.
  replace (ln x * (1 / 3) + ln x * (1 / 3) + ln x * (1 / 3)) with (ln x) by field.
  apply exp_ln; exact Hx.
Qed.

Lemma rpow_pow_three_one_third (x : R) : 0 < x -> rpow (x ^ 3) (1 / 3) = x.
Proof.
  intros Hx.
  rewrite rpow_of_pos by (apply pow_lt; exact Hx).
  rewrite ln_pow by exact Hx.
  replace (INR 3 * ln x * (1 / 3)) with (ln x) by (simpl; field).
  apply exp_ln; exact Hx.
Qed.

(* Functions that agree near x have the same derivative at x. *)
Lemma HasDerivAt_ext_loc (f g : R -> R) (l x d : R) :
  0 < d -> (forall y, Rabs (y - x) < d -> f y = g y) -> HasDerivAt g l x -> HasDerivAt f l x.
Proof.
  intros Hd E H eps Heps.
  destruct (H eps Heps) as [d' Hd'].
  assert (Hm : 0 < Rmin d d') by (apply Rmin_glb_lt; [exact Hd | apply cond_pos]).
  exists (mkposreal _ Hm); intros h Hh0 Hh; simpl in Hh.
  rewrite (E (x + h)), (E x).
  - apply Hd'; [exact Hh0 | eapply Rlt_le_trans; [exact Hh | apply Rmin_r]].
  - unfold Rminus; rewrite Rplus_opp_r, Rabs_R0; exact Hd.
  - replace (x + h - x) with h by ring; eapply Rlt_le_trans; [exact Hh | apply Rmin_l].
Qed.

(* The derivative r s ^ r / s of u |-> u ^ r at s > 0. *)
Lemma HasDerivAt_rpow_const (s r : R) :
  0 < s -> HasDerivAt (fun u => rpow u r) (rpow s r * (r / s)) s.
Proof.
  intros Hs.
  apply HasDerivAt_ext_loc with (g := fun u => exp (ln u * r)) (d := s); [exact Hs | |].
  - intros y Hy; apply rpow_of_pos.
    apply Rabs_def2 in Hy; lra.
  - rewrite rpow_of_pos by exact Hs.
    apply HasDerivAt_congr with (exp (ln s * r) * (/ s * r + ln s * 0));
      [unfold Rdiv; ring |].
    apply (HasDerivAt_comp (fun u => ln u * r) exp).
    + apply (HasDerivAt_mul ln (fun _ => r)); [exact (derivable_pt_lim_ln s Hs) |].
      apply HasDerivAt_const.
    + exact (derivable_pt_lim_exp (ln s * r)).
Qed.

Lemma DifferentiableAt_rpow_const (s r : R) : 0 < s -> DifferentiableAt (fun u => rpow u r) s.
Proof. intros Hs; exists (rpow s r * (r / s)); exact (HasDerivAt_rpow_const s r Hs). Qed.

Module GeneralizedCLM.

(* The height (b0^3 - 3 K t / 8) ^ (1 / 3) above the real line of the pole of
   -K / (b (x - i b)^2). *)
Definition height (K b0 t : R) : R := rpow (b0 ^ 3 - 3 * K * t / 8) (1 / 3).

(* The vorticity -2 K x / (x^2 + b^2)^2, where b is the height. *)
Definition vorticity (K b0 x t : R) : R := - (2 * K * x) / (x ^ 2 + height K b0 t ^ 2) ^ 2.

(* The velocity K x / (b (x^2 + b^2)), where b is the height. *)
Definition velocity (K b0 x t : R) : R :=
  K * x / (height K b0 t * (x ^ 2 + height K b0 t ^ 2)).

(* The vorticity and the velocity, space before time. *)
Definition fields (K b0 : R) : DeGregorio.Fields :=
  DeGregorio.mkFields (vorticity K b0) (velocity K b0).

(* The self-similar profile -2 K xi / (xi^2 + beta^2)^2 of the vorticity, where
   beta = (3 K / 8) ^ (1 / 3). *)
Definition profile (K xi : R) : R :=
  - (2 * K * xi) / (xi ^ 2 + rpow (3 * K / 8) (1 / 3) ^ 2) ^ 2.

Lemma height_eq_1 (K b0 t : R) : height K b0 t = rpow (b0 ^ 3 - 3 * K * t / 8) (1 / 3).
Proof. reflexivity. Qed.

Lemma vorticity_eq_1 (K b0 x t : R) :
  vorticity K b0 x t = - (2 * K * x) / (x ^ 2 + height K b0 t ^ 2) ^ 2.
Proof. reflexivity. Qed.

Lemma velocity_eq_1 (K b0 x t : R) :
  velocity K b0 x t = K * x / (height K b0 t * (x ^ 2 + height K b0 t ^ 2)).
Proof. reflexivity. Qed.

Lemma fields_eq_1 (K b0 : R) :
  fields K b0 = DeGregorio.mkFields (vorticity K b0) (velocity K b0).
Proof. reflexivity. Qed.

Lemma profile_eq_1 (K xi : R) :
  profile K xi = - (2 * K * xi) / (xi ^ 2 + rpow (3 * K / 8) (1 / 3) ^ 2) ^ 2.
Proof. reflexivity. Qed.

(* Before 8 b0^3 / (3 K) the cube b0^3 - 3 K t / 8 of the height is positive. *)
Theorem cube_pos (K b0 t : R) :
  0 < K -> t < 8 * b0 ^ 3 / (3 * K) -> 0 < b0 ^ 3 - 3 * K * t / 8.
Proof.
  intros hK ht.
  apply Rmult_lt_compat_r with (r := 3 * K) in ht; [| lra].
  unfold Rdiv in ht; rewrite Rmult_assoc, Rinv_l, Rmult_1_r in ht by lra.
  lra.
Qed.

(* The height is positive where its cube is. *)
Theorem height_pos (K b0 t : R) : 0 < b0 ^ 3 - 3 * K * t / 8 -> 0 < height K b0 t.
Proof. intros hc; apply rpow_pos; exact hc. Qed.

(* The cube of the height is b0^3 - 3 K t / 8, where this is positive. *)
Theorem height_pow_three (K b0 t : R) :
  0 < b0 ^ 3 - 3 * K * t / 8 -> height K b0 t ^ 3 = b0 ^ 3 - 3 * K * t / 8.
Proof. intros hc; apply rpow_one_third_pow_three; exact hc. Qed.

(* At time 0 the height is b0 > 0. *)
Theorem height_zero (K b0 : R) : 0 < b0 -> height K b0 0 = b0.
Proof.
  intros hb0; unfold height.
  replace (b0 ^ 3 - 3 * K * 0 / 8) with (b0 ^ 3) by (unfold Rdiv; ring).
  apply rpow_pow_three_one_third; exact hb0.
Qed.

(* The height b solves b' = -K / (8 b^2), where its cube is positive. *)
Theorem hasDerivAt_height (K b0 t : R) :
  0 < b0 ^ 3 - 3 * K * t / 8 ->
  HasDerivAt (height K b0) (- K / (8 * height K b0 t ^ 2)) t.
Proof.
  intros hc.
  assert (Hf : HasDerivAt (fun s => b0 ^ 3 - 3 * K * s / 8) (- (3 * K / 8)) t).
  { apply HasDerivAt_ext with (fun s => b0 ^ 3 - 3 * K / 8 * s); [intros s; field |].
    apply HasDerivAt_congr with (0 - 3 * K / 8 * 1); [ring |].
    apply HasDerivAt_sub; [apply HasDerivAt_const | apply HasDerivAt_const_mul, HasDerivAt_id]. }
  pose proof (HasDerivAt_comp (fun s => b0 ^ 3 - 3 * K * s / 8) (fun u => rpow u (1 / 3)) _ _ t
    Hf (HasDerivAt_rpow_const _ (1 / 3) hc)) as H.
  pose proof (height_pos K b0 t hc) as hb.
  pose proof (height_pow_three K b0 t hc) as h3.
  unfold height in hb, h3 |- *.
  eapply HasDerivAt_congr; [| exact H].
  set (h := rpow (b0 ^ 3 - 3 * K * t / 8) (1 / 3)) in *.
  rewrite <- h3; field; lra.
Qed.

Lemma sq_add_sq_pos (x b : R) : 0 < b -> 0 < x ^ 2 + b ^ 2.
Proof. intros hb; nra. Qed.

(* The time derivative -K^2 x / (b (x^2 + b^2)^3) of the vorticity, where the cube of the height
   is positive. *)
Theorem hasDerivAt_vorticity (K b0 x t : R) :
  0 < b0 ^ 3 - 3 * K * t / 8 ->
  HasDerivAt (vorticity K b0 x)
    (- (K ^ 2 * x) / (height K b0 t * (x ^ 2 + height K b0 t ^ 2) ^ 3)) t.
Proof.
  intros hc.
  pose proof (height_pos K b0 t hc) as hb.
  pose proof (hasDerivAt_height K b0 t hc) as Hh.
  pose proof (HasDerivAt_add (fun _ => x ^ 2) (fun s => height K b0 s ^ 2) _ _ t
    (HasDerivAt_const _ t) (HasDerivAt_pow (height K b0) 2 _ t Hh)) as HD.
  pose proof (HasDerivAt_pow (fun s => x ^ 2 + height K b0 s ^ 2) 2 _ t HD) as HD2.
  pose proof (sq_add_sq_pos x (height K b0 t) hb) as hd.
  pose proof (HasDerivAt_div (fun _ => - (2 * K * x)) (fun s => (x ^ 2 + height K b0 s ^ 2) ^ 2)
    0 _ t ltac:(apply pow_nonzero; lra) (HasDerivAt_const _ t) HD2) as H.
  unfold vorticity.
  eapply HasDerivAt_congr; [| exact H].
  simpl; field; lra.
Qed.

(* The spatial derivative 2 K (3 x^2 - b^2) / (x^2 + b^2)^3 of the vorticity, where the height
   b is positive. *)
Theorem hasDerivAt_vorticity_space (K b0 x t : R) :
  0 < height K b0 t ->
  HasDerivAt (fun y => vorticity K b0 y t)
    (2 * K * (3 * x ^ 2 - height K b0 t ^ 2) / (x ^ 2 + height K b0 t ^ 2) ^ 3) x.
Proof.
  intros hb; unfold vorticity.
  set (b := height K b0 t) in *.
  pose proof (sq_add_sq_pos x b hb) as hd.
  pose proof (HasDerivAt_add (fun y => y ^ 2) (fun _ => b ^ 2) _ _ x
    (HasDerivAt_pow (fun y => y) 2 _ x (HasDerivAt_id x)) (HasDerivAt_const _ x)) as HD.
  pose proof (HasDerivAt_pow (fun y => y ^ 2 + b ^ 2) 2 _ x HD) as HD2.
  pose proof (HasDerivAt_neg (fun y => 2 * K * y) _ x
    (HasDerivAt_const_mul (2 * K) (fun y => y) _ x (HasDerivAt_id x))) as HN.
  pose proof (HasDerivAt_div (fun y => - (2 * K * y)) (fun y => (y ^ 2 + b ^ 2) ^ 2) _ _ x
    ltac:(apply pow_nonzero; lra) HN HD2) as H.
  eapply HasDerivAt_congr; [| exact H].
  simpl; field; lra.
Qed.

(* The velocity gradient (K / b) (b^2 - x^2) / (b^2 + x^2)^2, where the height is positive. *)
Theorem hasDerivAt_velocity (K b0 x t : R) :
  0 < height K b0 t ->
  HasDerivAt (fun y => velocity K b0 y t)
    (K / height K b0 t * ((height K b0 t ^ 2 - x ^ 2) / (height K b0 t ^ 2 + x ^ 2) ^ 2)) x.
Proof.
  intros hb; unfold velocity.
  set (b := height K b0 t) in *.
  pose proof (sq_add_sq_pos x b hb) as hd.
  pose proof (HasDerivAt_const_mul K (fun y => y) _ x (HasDerivAt_id x)) as HN.
  pose proof (HasDerivAt_const_mul b (fun y => y ^ 2 + b ^ 2) _ x
    (HasDerivAt_add (fun y => y ^ 2) (fun _ => b ^ 2) _ _ x
      (HasDerivAt_pow (fun y => y) 2 _ x (HasDerivAt_id x)) (HasDerivAt_const _ x))) as HD.
  pose proof (HasDerivAt_div (fun y => K * y) (fun y => b * (y ^ 2 + b ^ 2)) _ _ x
    ltac:(apply Rgt_not_eq; apply Rmult_lt_0_compat; lra) HN HD) as H.
  eapply HasDerivAt_congr; [| exact H].
  simpl; field; split; lra.
Qed.

(* The vorticity is K / b times the derivative -2 b x / (b^2 + x^2)^2 of the Poisson kernel
   b / (b^2 + x^2), where the height b is positive. *)
Theorem vorticity_eq_deriv_poisson (K b0 t : R) :
  0 < height K b0 t ->
  (fun x => vorticity K b0 x t) =
    (fun x => K / height K b0 t *
      (- (2 * height K b0 t * x) / (height K b0 t ^ 2 + x ^ 2) ^ 2)).
Proof.
  intros hb; apply functional_extensionality; intros x; unfold vorticity.
  pose proof (sq_add_sq_pos x (height K b0 t) hb) as hd.
  field; lra.
Qed.

(* The fields are differentiable where the classical equation needs it, before
   8 b0^3 / (3 K). *)
Theorem hasClassicalRegularityOn (K b0 : R) :
  0 < K -> DeGregorio.HasClassicalRegularityOn (fields K b0) (Iio (8 * b0 ^ 3 / (3 * K))).
Proof.
  intros hK; split.
  - intros x t ht.
    pose proof (cube_pos K b0 t hK ht) as hc.
    pose proof (height_pos K b0 t hc) as hb.
    change (DifferentiableAt2
      (fun p => - (2 * K * fst p) /
        (fst p ^ 2 + rpow (b0 ^ 3 - 3 * K * snd p / 8) (1 / 3) ^ 2) ^ 2) (x, t)).
    apply DifferentiableAt2_div.
    + cbn [fst snd]; apply pow_nonzero, Rgt_not_eq, (sq_add_sq_pos x (height K b0 t) hb).
    + apply DifferentiableAt2_neg, DifferentiableAt2_const_mul, DifferentiableAt2_fst.
    + apply DifferentiableAt2_pow, DifferentiableAt2_add; apply DifferentiableAt2_pow;
        [apply DifferentiableAt2_fst |].
      apply (DifferentiableAt2_comp (fun u => rpow u (1 / 3))
        (fun q => b0 ^ 3 - 3 * K * snd q / 8)).
      * apply DifferentiableAt_rpow_const; exact hc.
      * apply DifferentiableAt2_sub; [apply DifferentiableAt2_const |].
        apply DifferentiableAt2_div; [cbn [fst snd]; lra | | apply DifferentiableAt2_const].
        apply DifferentiableAt2_const_mul, DifferentiableAt2_snd.
  - intros x t ht.
    exact (HasDerivAt_differentiableAt _ _ _
      (hasDerivAt_velocity K b0 x t (height_pos K b0 t (cube_pos K b0 t hK ht)))).
Qed.

(* The transport equation with a = 1 / 2, w_t + u w_x / 2 = u_x w, before 8 b0^3 / (3 K). *)
Theorem satisfiesTransportEquationOn (K b0 : R) :
  0 < K ->
  DeGregorio.SatisfiesTransportEquationOn (1 / 2) (fields K b0) (Iio (8 * b0 ^ 3 / (3 * K))).
Proof.
  intros hK x t ht.
  pose proof (cube_pos K b0 t hK ht) as hc.
  pose proof (height_pos K b0 t hc) as hb.
  change (deriv (vorticity K b0 x) t +
      1 / 2 * velocity K b0 x t * deriv (fun y => vorticity K b0 y t) x =
    deriv (fun y => velocity K b0 y t) x * vorticity K b0 x t).
  rewrite (HasDerivAt_deriv _ _ _ (hasDerivAt_vorticity K b0 x t hc)).
  rewrite (HasDerivAt_deriv _ _ _ (hasDerivAt_vorticity_space K b0 x t hb)).
  rewrite (HasDerivAt_deriv _ _ _ (hasDerivAt_velocity K b0 x t hb)).
  pose proof (sq_add_sq_pos x (height K b0 t) hb) as hd.
  unfold vorticity, velocity; field; lra.
Qed.

(* The level-0 solution w = odeSolution 2 (3 K / (8 b0^3)) is 3 K / (8 b^3), where the cube of
   the height is positive. *)
Theorem solution_two_eq (K b0 t : R) :
  0 < K -> 0 < b0 ^ 3 - 3 * K * t / 8 ->
  odeSolution 2 (3 * K / (8 * b0 ^ 3)) t = 3 * K / (8 * height K b0 t ^ 3).
Proof.
  intros hK hc.
  rewrite odeSolution_two, height_pow_three by exact hc.
  rewrite Rinv_div.
  replace (8 * b0 ^ 3 / (3 * K) - t) with (8 * (b0 ^ 3 - 3 * K * t / 8) / (3 * K))
    by (field; lra).
  rewrite Rinv_div; reflexivity.
Qed.

(* The maximum of |w(., t)| is sqrt 3 * 3 K / (8 b^3), attained at x = b / sqrt 3, where the
   height b is positive. *)
Theorem isGreatest_abs_vorticity (K b0 t : R) :
  0 < K -> 0 < height K b0 t ->
  IsGreatest (range (fun x => Rabs (vorticity K b0 x t)))
    (sqrt 3 * (3 * K / (8 * height K b0 t ^ 3))).
Proof.
  intros hK hb; unfold vorticity.
  set (b := height K b0 t) in *.
  set (s := sqrt 3).
  assert (Hs0 : 0 < s) by (apply sqrt_lt_R0; lra).
  assert (Hs : s * s = 3) by (apply sqrt_sqrt; lra).
  assert (Habs : forall x, Rabs (- (2 * K * x) / (x ^ 2 + b ^ 2) ^ 2) =
                           2 * K * Rabs x / (Rabs x ^ 2 + b ^ 2) ^ 2).
  { intros x; rewrite pow2_abs; unfold Rdiv.
    pose proof (sq_add_sq_pos x b hb) as hd.
    rewrite Rabs_mult, Rabs_Ropp, Rabs_inv, !Rabs_mult, (Rabs_pos_eq 2), (Rabs_pos_eq K)
      by lra.
    rewrite (Rabs_pos_eq ((x ^ 2 + b ^ 2) ^ 2)) by (apply pow_le; lra).
    reflexivity. }
  split.
  - exists (b / s).
    rewrite Habs, (Rabs_pos_eq (b / s)) by (apply Rlt_le, Rdiv_lt_0_compat; lra).
    replace ((b / s) ^ 2) with (b ^ 2 / 3) by (rewrite <- Hs; field; lra).
    replace (b / s) with (b * s / 3) by (rewrite <- Hs; field; lra).
    field; split; [lra | apply Rgt_not_eq; nra].
  - intros z [x <-].
    rewrite Habs.
    set (y := Rabs x).
    assert (Hy : 0 <= y) by apply Rabs_pos.
    assert (Hid : 3 * s * (y ^ 2 + b ^ 2) ^ 2 - 16 * b ^ 3 * y =
      (s * y - b) ^ 2 * (s * y ^ 2 + 2 * b * y + 3 * s * b ^ 2) -
      (s * s - 3) * (s * y ^ 4 + 3 * s * b ^ 2 * y ^ 2 - 6 * b ^ 3 * y)) by ring.
    rewrite Hs in Hid.
    assert (Hnn : 0 <= 3 * s * (y ^ 2 + b ^ 2) ^ 2 - 16 * b ^ 3 * y).
    { rewrite Hid.
      replace (3 - 3) with 0 by ring; rewrite Rmult_0_l, Rminus_0_r.
      apply Rmult_le_pos; [apply pow2_ge_0 |].
      assert (0 <= s * y ^ 2) by (apply Rmult_le_pos; [lra | apply pow2_ge_0]).
      assert (0 <= 2 * b * y) by (apply Rmult_le_pos; [lra | exact Hy]).
      assert (0 <= 3 * s * b ^ 2) by (apply Rmult_le_pos; [lra | apply pow2_ge_0]).
      lra. }
    pose proof (sq_add_sq_pos y b hb) as hd.
    assert (E : s * (3 * K / (8 * b ^ 3)) - 2 * K * y / (y ^ 2 + b ^ 2) ^ 2 =
                K * (3 * s * (y ^ 2 + b ^ 2) ^ 2 - 16 * b ^ 3 * y) /
                  (8 * b ^ 3 * (y ^ 2 + b ^ 2) ^ 2)) by (field; lra).
    assert (P : 0 <= K * (3 * s * (y ^ 2 + b ^ 2) ^ 2 - 16 * b ^ 3 * y) /
                       (8 * b ^ 3 * (y ^ 2 + b ^ 2) ^ 2)).
    { apply Rmult_le_pos; [apply Rmult_le_pos; lra |].
      apply Rlt_le, Rinv_0_lt_compat, Rmult_lt_0_compat;
        [apply Rmult_lt_0_compat; [lra | apply pow_lt; lra] | apply pow_lt; lra]. }
    lra.
Qed.

(* The vorticity is self-similar: w (x, t) = (T - t)^-1 profile K (x / (T - t) ^ (1 / 3))
   before T = 8 b0^3 / (3 K). *)
Theorem vorticity_eq_profile (K b0 x t : R) :
  0 < K -> t < 8 * b0 ^ 3 / (3 * K) ->
  vorticity K b0 x t = / (8 * b0 ^ 3 / (3 * K) - t) *
    profile K (x / rpow (8 * b0 ^ 3 / (3 * K) - t) (1 / 3)).
Proof.
  intros hK ht.
  set (tau := 8 * b0 ^ 3 / (3 * K) - t).
  assert (htau : 0 < tau) by (unfold tau; lra).
  set (r := rpow tau (1 / 3)).
  assert (hr : 0 < r) by (apply rpow_pos; exact htau).
  assert (hr3 : r ^ 3 = tau) by (apply rpow_one_third_pow_three; exact htau).
  set (beta := rpow (3 * K / 8) (1 / 3)).
  assert (hbeta : 0 < beta) by (apply rpow_pos; lra).
  assert (hh : height K b0 t = beta * r).
  { unfold beta, r; rewrite <- rpow_mul by lra.
    unfold height, tau; f_equal; field; lra. }
  unfold vorticity, profile; fold beta; rewrite hh, <- hr3.
  pose proof (sq_add_sq_pos x (beta * r) ltac:(apply Rmult_lt_0_compat; lra)) as hd.
  pose proof (sq_add_sq_pos (x / r) beta hbeta) as hd'.
  field; repeat split; lra.
Qed.

(* The member K = sqrt (3 / 8) has the self-similar profile -2 K xi / (xi^2 + K^2)^2, because
   (3 K / 8) ^ (1 / 3) = K there. *)
Theorem profile_sqrt (xi : R) :
  profile (sqrt (3 / 8)) xi = - (2 * sqrt (3 / 8) * xi) / (xi ^ 2 + sqrt (3 / 8) ^ 2) ^ 2.
Proof.
  unfold profile.
  set (k := sqrt (3 / 8)).
  assert (hk : 0 < k) by (apply sqrt_lt_R0; lra).
  assert (hk2 : k * k = 3 / 8) by (apply sqrt_sqrt; lra).
  replace (3 * k / 8) with (k ^ 3) by (simpl; rewrite <- (Rmult_assoc k k), hk2; field).
  rewrite rpow_pow_three_one_third by exact hk.
  reflexivity.
Qed.

(* The initial vorticity -2 K x / (x^2 + b0^2)^2 for b0 > 0. *)
Theorem vorticity_zero (K b0 x : R) :
  0 < b0 -> vorticity K b0 x 0 = - (2 * K * x) / (x ^ 2 + b0 ^ 2) ^ 2.
Proof. intros hb0; unfold vorticity; rewrite height_zero by exact hb0; reflexivity. Qed.

(* The velocity vanishes at the origin. *)
Theorem velocity_zero (K b0 t : R) : velocity K b0 0 t = 0.
Proof. unfold velocity, Rdiv; ring. Qed.

End GeneralizedCLM.

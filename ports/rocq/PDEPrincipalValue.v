(* Principal values and integrals of the Poisson kernels on the real line (PDE/Analysis of
   LeanPDE): real multiples of principal values (HasHilbertPV.const_mul), the principal value of
   the derivative of the Poisson kernel (hasHilbertPV_deriv_poisson) and the integral of the
   square of the conjugate Poisson kernel (integral_sq_conjugate_poisson). The integrals are
   evaluated through explicit antiderivatives (PDEIntegralFacts) and limits at infinity in the
   variable s = 1 / n. *)
From Stdlib Require Import Reals Lra Lia FunctionalExtensionality.
From PDEPort Require Import PDEBase PDEIntegral PDEPrelude PDECalculus PDEIntegralFacts.
Open Scope R_scope.

(** ** Real multiples of principal values *)

(* PDE.Analysis.HasHilbertPV.const_mul *)
Theorem HasHilbertPV_const_mul (f : R -> R) (x h : R) :
  HasHilbertPV f x h -> forall c, HasHilbertPV (fun y => c * f y) x (c * h).
Proof.
  intros [Hint Hlim] c.
  assert (E : forall eps, indicator (fun t => eps < Rabs t) (fun t => c * f (x - t) / t) =
    (fun t => c * indicator (fun t => eps < Rabs t) (fun t => f (x - t) / t) t)).
  { intros eps; apply functional_extensionality; intros t; unfold indicator.
    destruct (pdec (eps < Rabs t)); [unfold Rdiv; ring | ring]. }
  unfold HasHilbertPV; cbv beta; split.
  - intros eps Heps; unfold IntegrableOn; rewrite E.
    apply Integrable_const_mul; exact (Hint eps Heps).
  - intros eta Heta.
    assert (Hc : 0 < Rabs c + 1) by (pose proof (Rabs_pos c); lra).
    destruct (Hlim (eta / (Rabs c + 1))) as [delta [Hdelta Hd]];
      [apply Rdiv_lt_0_compat; assumption |].
    exists delta; split; [exact Hdelta |].
    intros eps Heps Hed.
    assert (Ht : hilbertTruncation (fun y => c * f y) x eps = c * hilbertTruncation f x eps).
    { unfold hilbertTruncation, set_integral; cbv beta; rewrite E.
      rewrite integral_const_mul by exact (Hint eps Heps); ring. }
    rewrite Ht.
    replace (c * hilbertTruncation f x eps - c * h) with (c * (hilbertTruncation f x eps - h))
      by ring.
    rewrite Rabs_mult.
    specialize (Hd eps Heps Hed).
    apply Rle_lt_trans with (Rabs c * (eta / (Rabs c + 1))).
    + apply Rmult_le_compat_l; [apply Rabs_pos | lra].
    + apply Rlt_le_trans with ((Rabs c + 1) * (eta / (Rabs c + 1)));
        [apply Rmult_lt_compat_r; [apply Rdiv_lt_0_compat; assumption | lra] |].
      right; field; lra.
Qed.

(** ** Derivatives of explicit expressions *)

Lemma HasDerivAt_ln_comp (f : R -> R) (lf x : R) :
  0 < f x -> HasDerivAt f lf x -> HasDerivAt (fun y => ln (f y)) (lf / f x) x.
Proof.
  intros Hx Hf.
  apply HasDerivAt_congr with (/ f x * lf); [unfold Rdiv; ring |].
  exact (HasDerivAt_comp f ln lf (/ f x) x Hf (derivable_pt_lim_ln (f x) Hx)).
Qed.

(* Derivatives of explicit expressions, with the derivative left open; side conditions are left
   as goals. *)
Ltac deriv_tac :=
  repeat first
    [ apply HasDerivAt_const | apply HasDerivAt_id
    | apply HasDerivAt_div | apply HasDerivAt_inv
    | apply HasDerivAt_add | apply HasDerivAt_sub | apply HasDerivAt_neg
    | apply HasDerivAt_mul | apply HasDerivAt_pow
    | apply HasDerivAt_atan | apply HasDerivAt_ln_comp ].

Lemma sq_add_pos (e : R) : 0 < e -> forall y, 0 < e ^ 2 + y ^ 2.
Proof. intros He y; pose proof (pow_lt e 2 He); pose proof (pow2_ge_0 y); lra. Qed.

Lemma sq_pos_of_neq (t : R) : t <> 0 -> 0 < t ^ 2.
Proof.
  intros Ht; destruct (Rtotal_order t 0) as [H | [H | H]]; [nra | contradiction | nra].
Qed.

(** ** Limits at infinity *)

Lemma Un_cv_continuous_inv_eq (u : nat -> R) (phi : R -> R) (N : nat) (L : R) :
  continuity_pt phi 0 -> phi 0 = L -> (forall n, (N <= n)%nat -> u n = phi (/ INR n)) ->
  Un_cv u L.
Proof. intros Hc <- E; exact (Un_cv_continuous_inv u phi N Hc E). Qed.

Lemma INR_large (a : R) : exists N : nat, forall n, (N <= n)%nat -> a < INR n /\ 0 < INR n.
Proof.
  destruct (INR_unbounded (Rmax a 0)) as [N HN].
  exists N; intros n Hn.
  pose proof (le_INR _ _ Hn); pose proof (Rmax_l a 0); pose proof (Rmax_r a 0).
  split; lra.
Qed.

Lemma Un_cv_atan_pos (a e : R) : 0 < e -> Un_cv (fun n => atan ((INR n - a) / e)) (PI / 2).
Proof.
  intros He.
  destruct (INR_large a) as [N HN].
  apply (Un_cv_continuous_inv_eq _ (fun s => PI / 2 - atan (e * s / (1 - a * s))) N).
  - apply DifferentiableAt_continuity_pt; diff_tac; cbv beta; lra.
  - cbv beta; replace (e * 0 / (1 - a * 0)) with 0 by (field; lra).
    rewrite atan_0; ring.
  - intros n Hn; destruct (HN n Hn) as [Han Hn0]; cbv beta.
    assert (Hs : a * / INR n < 1).
    { apply Rmult_lt_reg_r with (INR n); [exact Hn0 |].
      rewrite Rmult_assoc, Rinv_l, Rmult_1_r, Rmult_1_l by lra; exact Han. }
    rewrite <- atan_inv.
    + f_equal; field; lra.
    + apply Rdiv_lt_0_compat; [| lra].
      apply Rmult_lt_0_compat; [exact He | apply Rinv_0_lt_compat; exact Hn0].
Qed.

Lemma Un_cv_atan_neg (a e : R) :
  0 < e -> Un_cv (fun n => atan ((- INR n - a) / e)) (- (PI / 2)).
Proof.
  intros He.
  apply (Un_cv_ext_tail _ (opp_seq (fun n => atan ((INR n - - a) / e))) _ 0).
  - intros n _; unfold opp_seq; rewrite <- atan_opp; f_equal; field; lra.
  - apply CV_opp, Un_cv_atan_pos; exact He.
Qed.

Lemma Un_cv_rat_pos (a b e : R) :
  0 < e -> Un_cv (fun n => (INR n - a) / (e ^ 2 + (INR n - b) ^ 2)) 0.
Proof.
  intros He.
  apply (Un_cv_continuous_inv_eq _
    (fun s => s * (1 - a * s) / (e ^ 2 * s ^ 2 + (1 - b * s) ^ 2)) 1).
  - apply DifferentiableAt_continuity_pt; diff_tac; cbv beta; lra.
  - cbv beta; unfold Rdiv; ring.
  - intros n Hn; cbv beta.
    assert (Hn0 : 0 < INR n) by (apply lt_0_INR; lia).
    pose proof (sq_add_pos e He (INR n - b)) as Hq.
    assert (Hq' : 0 < e ^ 2 * (/ INR n) ^ 2 + (1 - b * / INR n) ^ 2).
    { pose proof (pow2_ge_0 (1 - b * / INR n)).
      assert (0 < e ^ 2 * (/ INR n) ^ 2)
        by (apply Rmult_lt_0_compat; apply pow_lt; [exact He | apply Rinv_0_lt_compat; lra]).
      lra. }
    field; repeat split; lra.
Qed.

Lemma Un_cv_rat_neg (a b e : R) :
  0 < e -> Un_cv (fun n => (- INR n - a) / (e ^ 2 + (- INR n - b) ^ 2)) 0.
Proof.
  intros He.
  apply (Un_cv_continuous_inv_eq _
    (fun s => s * (- 1 - a * s) / (e ^ 2 * s ^ 2 + (- 1 - b * s) ^ 2)) 1).
  - apply DifferentiableAt_continuity_pt; diff_tac; cbv beta; lra.
  - cbv beta; unfold Rdiv; ring.
  - intros n Hn; cbv beta.
    assert (Hn0 : 0 < INR n) by (apply lt_0_INR; lia).
    pose proof (sq_add_pos e He (- INR n - b)) as Hq.
    assert (Hq' : 0 < e ^ 2 * (/ INR n) ^ 2 + (- 1 - b * / INR n) ^ 2).
    { pose proof (pow2_ge_0 (- 1 - b * / INR n)).
      assert (0 < e ^ 2 * (/ INR n) ^ 2)
        by (apply Rmult_lt_0_compat; apply pow_lt; [exact He | apply Rinv_0_lt_compat; lra]).
      lra. }
    field; repeat split; lra.
Qed.

Lemma Un_cv_ln_ratio (a b e : R) :
  0 < e -> Un_cv (fun n => ln (e ^ 2 + (INR n - a) ^ 2) - ln (e ^ 2 + (- INR n - b) ^ 2)) 0.
Proof.
  intros He.
  apply (Un_cv_continuous_inv_eq _
    (fun s => ln (e ^ 2 * s ^ 2 + (1 - a * s) ^ 2) - ln (e ^ 2 * s ^ 2 + (- 1 - b * s) ^ 2)) 1).
  - apply DifferentiableAt_continuity_pt; diff_tac; cbv beta; lra.
  - cbv beta.
    replace (e ^ 2 * 0 ^ 2 + (1 - a * 0) ^ 2) with 1 by ring.
    replace (e ^ 2 * 0 ^ 2 + (- 1 - b * 0) ^ 2) with 1 by ring.
    rewrite ln_1; ring.
  - intros n Hn; cbv beta.
    assert (Hn0 : 0 < INR n) by (apply lt_0_INR; lia).
    set (s := / INR n).
    assert (Hs : 0 < s) by (apply Rinv_0_lt_compat; exact Hn0).
    assert (E1 : e ^ 2 + (INR n - a) ^ 2 = INR n ^ 2 * (e ^ 2 * s ^ 2 + (1 - a * s) ^ 2))
      by (unfold s; field; lra).
    assert (E2 : e ^ 2 + (- INR n - b) ^ 2 = INR n ^ 2 * (e ^ 2 * s ^ 2 + (- 1 - b * s) ^ 2))
      by (unfold s; field; lra).
    assert (Pe : 0 < e ^ 2 * s ^ 2) by (apply Rmult_lt_0_compat; apply pow_lt; assumption).
    assert (P1 : 0 < e ^ 2 * s ^ 2 + (1 - a * s) ^ 2)
      by (pose proof (pow2_ge_0 (1 - a * s)); lra).
    assert (P2 : 0 < e ^ 2 * s ^ 2 + (- 1 - b * s) ^ 2)
      by (pose proof (pow2_ge_0 (- 1 - b * s)); lra).
    assert (Pn : 0 < INR n ^ 2) by (apply pow_lt; exact Hn0).
    rewrite E1, E2, !ln_mult by assumption; ring.
Qed.

(** ** The principal value of the derivative of the Poisson kernel *)

(* An antiderivative in t of f (x - t) / t on t <> 0, for f y = -2 e y / (e^2 + y^2)^2. *)
Definition pvG (e x t : R) : R :=
  e * x / (x ^ 2 + e ^ 2) ^ 2 * (ln (e ^ 2 + (x - t) ^ 2) - ln (t ^ 2)) +
  (e ^ 2 - x ^ 2) / (x ^ 2 + e ^ 2) ^ 2 * atan ((t - x) / e) +
  e / (x ^ 2 + e ^ 2) * ((t - 2 * x) / (e ^ 2 + (x - t) ^ 2)).

Lemma hasDerivAt_pvG (e x t : R) :
  0 < e -> t <> 0 ->
  HasDerivAt (pvG e x) (- (2 * e * (x - t)) / (e ^ 2 + (x - t) ^ 2) ^ 2 / t) t.
Proof.
  intros He Ht.
  pose proof (sq_add_pos e He (x - t)) as Hq.
  pose proof (sq_add_pos e He (t - x)) as Hq'.
  pose proof (sq_add_pos e He x) as Hm.
  pose proof (sq_pos_of_neq t Ht) as Ht2.
  assert (H1 : 0 < 1 + ((t - x) / e) ^ 2) by (pose proof (pow2_ge_0 ((t - x) / e)); lra).
  unfold pvG.
  eapply HasDerivAt_congr; [| deriv_tac]; [| cbv beta; lra ..].
  cbn [INR Init.Nat.pred]; field; repeat split; try assumption; lra.
Qed.

(* The integrand of the truncations is dominated by 1 / (eps (e^2 + (x - t)^2)) on
   eps < |t|. *)
Lemma integrableOn_deriv_poisson (e x eps : R) :
  0 < e -> 0 < eps ->
  IntegrableOn (fun t => - (2 * e * (x - t)) / (e ^ 2 + (x - t) ^ 2) ^ 2 / t)
    (fun t => eps < Rabs t).
Proof.
  intros He Heps.
  pose proof (sq_add_pos e He) as Hq.
  assert (Hee : 0 < eps * e) by (apply Rmult_lt_0_compat; assumption).
  apply (IntegrableOn_cutoff _ (fun t => / (eps * (e ^ 2 + (x - t) ^ 2)))
    (fun t => atan ((t - x) / e) / (eps * e)) eps (PI / (eps * e))); [exact Heps | | | | |].
  - intros t Ht.
    assert (Ht0 : t <> 0) by (intros ->; rewrite Rabs_R0 in Ht; lra).
    apply DifferentiableAt_continuity_pt; diff_tac;
      cbv beta; first [exact Ht0 | apply pow_nonzero, Rgt_not_eq, Hq | lra].
  - intros t Ht; cbv beta.
    set (r := x - t).
    set (q := e ^ 2 + r ^ 2).
    assert (Hq0 : 0 < q) by apply Hq.
    assert (Hat : 0 < Rabs t) by lra.
    assert (E : Rabs (- (2 * e * r) / q ^ 2 / t) = 2 * e * Rabs r * / q ^ 2 * / Rabs t).
    { unfold Rdiv; rewrite !Rabs_mult, Rabs_Ropp, !Rabs_inv, !Rabs_mult.
      rewrite (Rabs_pos_eq 2), (Rabs_pos_eq e), (Rabs_pos_eq (q ^ 2))
        by (try apply pow_le; lra).
      reflexivity. }
    rewrite E.
    assert (H1 : 2 * e * Rabs r <= q).
    { unfold q; rewrite <- (pow2_abs r).
      pose proof (pow2_ge_0 (Rabs r - e)); lra. }
    assert (H2 : / Rabs t <= / eps) by (apply Rinv_le_contravar; lra).
    apply Rle_trans with (q * / q ^ 2 * / eps).
    + apply Rmult_le_compat.
      * apply Rmult_le_pos; [| apply Rlt_le, Rinv_0_lt_compat, pow_lt; exact Hq0].
        apply Rmult_le_pos; [lra | apply Rabs_pos].
      * apply Rlt_le, Rinv_0_lt_compat; exact Hat.
      * apply Rmult_le_compat_r; [apply Rlt_le, Rinv_0_lt_compat, pow_lt; exact Hq0 | exact H1].
      * exact H2.
    + right; field; lra.
  - intros t; cbv beta; left.
    apply Rinv_0_lt_compat, Rmult_lt_0_compat; [exact Heps | apply Hq].
  - intros t.
    pose proof (Hq (x - t)); pose proof (Hq (t - x)).
    assert (H1 : 0 < 1 + ((t - x) / e) ^ 2) by (pose proof (pow2_ge_0 ((t - x) / e)); lra).
    eapply HasDerivAt_congr; [| deriv_tac]; [| cbv beta; lra ..].
    cbn [INR Init.Nat.pred]; field; repeat split; lra.
  - intros a b _; cbv beta.
    pose proof (atan_bound ((b - x) / e)); pose proof (atan_bound ((a - x) / e)).
    assert (Hi : 0 < / (eps * e)) by (apply Rinv_0_lt_compat; exact Hee).
    replace (atan ((b - x) / e) / (eps * e) - atan ((a - x) / e) / (eps * e)) with
      ((atan ((b - x) / e) - atan ((a - x) / e)) * / (eps * e)) by (unfold Rdiv; ring).
    apply Rmult_le_compat_r; lra.
Qed.

Lemma pvG_limit (e x : R) :
  0 < e ->
  Un_cv (fun n => pvG e x (INR n) - pvG e x (- INR n))
    (e * x / (x ^ 2 + e ^ 2) ^ 2 * 0 +
     (e ^ 2 - x ^ 2) / (x ^ 2 + e ^ 2) ^ 2 * (PI / 2 - - (PI / 2)) +
     e / (x ^ 2 + e ^ 2) * (0 - 0)).
Proof.
  intros He.
  apply (Un_cv_ext_tail _ (fun n =>
    e * x / (x ^ 2 + e ^ 2) ^ 2 *
      (ln (e ^ 2 + (INR n - x) ^ 2) - ln (e ^ 2 + (- INR n - x) ^ 2)) +
    (e ^ 2 - x ^ 2) / (x ^ 2 + e ^ 2) ^ 2 *
      (atan ((INR n - x) / e) - atan ((- INR n - x) / e)) +
    e / (x ^ 2 + e ^ 2) *
      ((INR n - 2 * x) / (e ^ 2 + (INR n - x) ^ 2) -
       (- INR n - 2 * x) / (e ^ 2 + (- INR n - x) ^ 2))) _ 0).
  - intros n _; unfold pvG.
    replace ((x - INR n) ^ 2) with ((INR n - x) ^ 2) by ring.
    replace ((x - - INR n) ^ 2) with ((- INR n - x) ^ 2) by ring.
    replace ((- INR n) ^ 2) with (INR n ^ 2) by ring.
    ring.
  - apply CV_plus; [apply CV_plus |]; apply Un_cv_scal.
    + apply Un_cv_ln_ratio; exact He.
    + apply CV_minus; [apply Un_cv_atan_pos | apply Un_cv_atan_neg]; exact He.
    + apply CV_minus; [apply Un_cv_rat_pos | apply Un_cv_rat_neg]; exact He.
Qed.

(* PDE.Analysis.hasHilbertPV_deriv_poisson: the principal value of the Hilbert transform of the
   derivative -2 e y / (e^2 + y^2)^2 of the Poisson kernel at x is (e^2 - x^2) / (e^2 + x^2)^2. *)
Theorem hasHilbertPV_deriv_poisson (e : R) :
  0 < e -> forall x,
    HasHilbertPV (fun y => - (2 * e * y) / (e ^ 2 + y ^ 2) ^ 2) x
      ((e ^ 2 - x ^ 2) / (e ^ 2 + x ^ 2) ^ 2).
Proof.
  intros He x.
  pose proof (sq_add_pos e He) as Hq.
  pose proof (Hq x) as Hm.
  pose proof PI_RGT_0 as HPI.
  replace ((e ^ 2 - x ^ 2) / (e ^ 2 + x ^ 2) ^ 2) with
    ((e * x / (x ^ 2 + e ^ 2) ^ 2 * 0 +
      (e ^ 2 - x ^ 2) / (x ^ 2 + e ^ 2) ^ 2 * (PI / 2 - - (PI / 2)) +
      e / (x ^ 2 + e ^ 2) * (0 - 0)) / PI)
    by (field; repeat split; lra).
  apply (HasHilbertPV_of_antiderivative _ (pvG e x)).
  - intros eps Heps; cbv beta.
    exact (integrableOn_deriv_poisson e x eps He Heps).
  - intros t Ht; cbv beta; exact (hasDerivAt_pvG e x t He Ht).
  - exact (pvG_limit e x He).
  - intros eta Heta.
    set (psi := fun s =>
      e * x / (x ^ 2 + e ^ 2) ^ 2 * (ln (e ^ 2 + (x - - s) ^ 2) - ln (e ^ 2 + (x - s) ^ 2)) +
      (e ^ 2 - x ^ 2) / (x ^ 2 + e ^ 2) ^ 2 * (atan ((- s - x) / e) - atan ((s - x) / e)) +
      e / (x ^ 2 + e ^ 2) *
        ((- s - 2 * x) / (e ^ 2 + (x - - s) ^ 2) - (s - 2 * x) / (e ^ 2 + (x - s) ^ 2))).
    assert (Hpsi : forall s, pvG e x (- s) - pvG e x s = psi s).
    { intros s; unfold pvG, psi.
      replace ((- s) ^ 2) with (s ^ 2) by ring.
      ring. }
    assert (Hc : continuity_pt psi 0).
    { apply DifferentiableAt_continuity_pt; unfold psi; diff_tac;
        cbv beta; first [apply Hq | apply Rgt_not_eq, Hq | lra]. }
    assert (H0 : psi 0 = 0) by (unfold psi; cbv beta; rewrite Ropp_0; ring).
    destruct (continuity_pt_lim psi 0 Hc eta Heta) as [delta [Hd H]].
    exists delta; split; [exact Hd |].
    intros s Hs Hsd; rewrite Hpsi.
    replace (psi s) with (psi s - psi 0) by (rewrite H0; ring).
    apply H; rewrite Rminus_0_r, Rabs_pos_eq by lra; exact Hsd.
Qed.

(** ** The integral of the square of the shifted conjugate Poisson kernel *)

(* An antiderivative of ((x - a) / (e^2 + (x - a)^2))^2. *)
Definition sqG (e a x : R) : R :=
  (atan ((x - a) / e) / e - (x - a) / (e ^ 2 + (x - a) ^ 2)) / 2.

Lemma div_le_inv (r q e : R) : 0 < e -> 0 < q -> r * e <= q -> r / q <= / e.
Proof.
  intros He Hq H.
  apply Rmult_le_reg_r with (q * e); [apply Rmult_lt_0_compat; assumption |].
  replace (r / q * (q * e)) with (r * e) by (field; lra).
  replace (/ e * (q * e)) with q by (field; lra).
  exact H.
Qed.

Lemma integral_sq_shift (e a : R) :
  0 < e ->
  Integrable (fun x => ((x - a) / (e ^ 2 + (x - a) ^ 2)) ^ 2) /\
  integral (fun x => ((x - a) / (e ^ 2 + (x - a) ^ 2)) ^ 2) = PI / (2 * e).
Proof.
  intros He.
  pose proof (sq_add_pos e He) as Hq.
  pose proof PI_RGT_0 as HPI.
  replace (PI / (2 * e)) with (/ 2 * (/ e * (PI / 2 - - (PI / 2)) - (0 - 0)))
    by (field; lra).
  apply (integral_of_antiderivative _ (sqG e a) (PI / e + / e)).
  - intros t; cbv beta; apply pow2_ge_0.
  - intros t; cbv beta; unfold sqG.
    pose proof (Hq (t - a)).
    assert (H1 : 0 < 1 + ((t - a) / e) ^ 2) by (pose proof (pow2_ge_0 ((t - a) / e)); lra).
    eapply HasDerivAt_congr; [| deriv_tac]; [| cbv beta; lra ..].
    cbn [INR Init.Nat.pred]; field; repeat split; lra.
  - intros t; unfold sqG.
    set (r := t - a).
    assert (Hie : 0 < / e) by (apply Rinv_0_lt_compat; exact He).
    assert (HPe : 0 < PI * / e) by (apply Rmult_lt_0_compat; [exact HPI | exact Hie]).
    pose proof (atan_bound (r / e)) as [Hb1 Hb2].
    assert (HA1 : atan (r / e) * / e <= PI * / e) by (apply Rmult_le_compat_r; lra).
    assert (HA2 : - PI * / e <= atan (r / e) * / e) by (apply Rmult_le_compat_r; lra).
    assert (HB1 : r / (e ^ 2 + r ^ 2) <= / e).
    { apply div_le_inv; [exact He | apply Hq |].
      pose proof (pow2_ge_0 (r - e)); pose proof (pow2_ge_0 r); pose proof (pow2_ge_0 e); lra. }
    assert (HB2 : - r / (e ^ 2 + r ^ 2) <= / e).
    { apply div_le_inv; [exact He | apply Hq |].
      pose proof (pow2_ge_0 (r + e)); pose proof (pow2_ge_0 r); pose proof (pow2_ge_0 e); lra. }
    assert (HB3 : - r / (e ^ 2 + r ^ 2) = - (r / (e ^ 2 + r ^ 2)))
      by (field; apply Rgt_not_eq, Hq).
    rewrite HB3 in HB2.
    apply Rabs_le; unfold Rdiv at 1 4 5; split; lra.
  - apply (Un_cv_ext_tail _ (fun n => / 2 * (/ e *
        (atan ((INR n - a) / e) - atan ((- INR n - a) / e)) -
        ((INR n - a) / (e ^ 2 + (INR n - a) ^ 2) -
         (- INR n - a) / (e ^ 2 + (- INR n - a) ^ 2)))) _ 0).
    + intros n _; unfold sqG, Rdiv; ring.
    + apply Un_cv_scal, CV_minus; [apply Un_cv_scal, CV_minus | apply CV_minus].
      * apply Un_cv_atan_pos; exact He.
      * apply Un_cv_atan_neg; exact He.
      * apply Un_cv_rat_pos; exact He.
      * apply Un_cv_rat_neg; exact He.
Qed.

(* PDE.Analysis.integral_sq_conjugate_poisson: the integral of the square of the conjugate
   Poisson kernel x / (e^2 + x^2) is pi / (2 e). *)
Theorem integral_sq_conjugate_poisson (e : R) :
  0 < e -> integral (fun x => (x / (e ^ 2 + x ^ 2)) ^ 2) = PI / (2 * e).
Proof.
  intros He.
  replace (fun x => (x / (e ^ 2 + x ^ 2)) ^ 2) with
    (fun x => ((x - 0) / (e ^ 2 + (x - 0) ^ 2)) ^ 2)
    by (apply functional_extensionality; intros x; rewrite Rminus_0_r; reflexivity).
  exact (proj2 (integral_sq_shift e 0 He)).
Qed.

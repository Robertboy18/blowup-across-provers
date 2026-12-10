(* Derivative rules for HasDerivAt, deriv and differentiability on R * R (PDEPrelude), in the
   pointwise form fun y => f y + g y that the explicit fields are written in. *)
From Stdlib Require Import Reals Lra Classical_Prop.
From PDEPort Require Import PDEPrelude.
Open Scope R_scope.

(** ** Derivatives of functions of one variable *)

Lemma HasDerivAt_ext (f g : R -> R) (l x : R) :
  (forall y, f y = g y) -> HasDerivAt g l x -> HasDerivAt f l x.
Proof.
  intros E H eps Heps.
  destruct (H eps Heps) as [d Hd].
  exists d; intros h Hh0 Hh.
  rewrite !E; exact (Hd h Hh0 Hh).
Qed.

Lemma HasDerivAt_congr (f : R -> R) (l l' x : R) :
  l = l' -> HasDerivAt f l x -> HasDerivAt f l' x.
Proof. intros <-; exact (fun H => H). Qed.

Lemma HasDerivAt_const (c x : R) : HasDerivAt (fun _ => c) 0 x.
Proof. exact (derivable_pt_lim_const c x). Qed.

Lemma HasDerivAt_id (x : R) : HasDerivAt (fun y => y) 1 x.
Proof. exact (derivable_pt_lim_id x). Qed.

Lemma HasDerivAt_add (f g : R -> R) (lf lg x : R) :
  HasDerivAt f lf x -> HasDerivAt g lg x -> HasDerivAt (fun y => f y + g y) (lf + lg) x.
Proof. intros Hf Hg; exact (derivable_pt_lim_plus f g x lf lg Hf Hg). Qed.

Lemma HasDerivAt_sub (f g : R -> R) (lf lg x : R) :
  HasDerivAt f lf x -> HasDerivAt g lg x -> HasDerivAt (fun y => f y - g y) (lf - lg) x.
Proof. intros Hf Hg; exact (derivable_pt_lim_minus f g x lf lg Hf Hg). Qed.

Lemma HasDerivAt_neg (f : R -> R) (lf x : R) :
  HasDerivAt f lf x -> HasDerivAt (fun y => - f y) (- lf) x.
Proof. intros Hf; exact (derivable_pt_lim_opp f x lf Hf). Qed.

Lemma HasDerivAt_mul (f g : R -> R) (lf lg x : R) :
  HasDerivAt f lf x -> HasDerivAt g lg x ->
  HasDerivAt (fun y => f y * g y) (lf * g x + f x * lg) x.
Proof. intros Hf Hg; exact (derivable_pt_lim_mult f g x lf lg Hf Hg). Qed.

Lemma HasDerivAt_const_mul (c : R) (f : R -> R) (lf x : R) :
  HasDerivAt f lf x -> HasDerivAt (fun y => c * f y) (c * lf) x.
Proof. intros Hf; exact (derivable_pt_lim_scal f c x lf Hf). Qed.

Lemma HasDerivAt_comp (f g : R -> R) (lf lg x : R) :
  HasDerivAt f lf x -> HasDerivAt g lg (f x) -> HasDerivAt (fun y => g (f y)) (lg * lf) x.
Proof. intros Hf Hg; exact (derivable_pt_lim_comp f g x lf lg Hf Hg). Qed.

Lemma HasDerivAt_inv_id (x : R) : x <> 0 -> HasDerivAt (fun y => / y) (- / x ^ 2) x.
Proof.
  intros Hx.
  apply HasDerivAt_ext with (fun y => 1 / y); [intros y; unfold Rdiv; ring |].
  apply HasDerivAt_congr with ((0 * x - 1 * 1) / x²);
    [unfold Rsqr; field; exact Hx |].
  exact (derivable_pt_lim_div (fct_cte 1) id x 0 1 (derivable_pt_lim_const 1 x)
           (derivable_pt_lim_id x) Hx).
Qed.

Lemma HasDerivAt_inv (f : R -> R) (lf x : R) :
  f x <> 0 -> HasDerivAt f lf x -> HasDerivAt (fun y => / f y) (- lf / f x ^ 2) x.
Proof.
  intros Hx Hf.
  apply HasDerivAt_congr with (- / f x ^ 2 * lf); [unfold Rdiv; ring |].
  exact (HasDerivAt_comp f (fun y => / y) lf _ x Hf (HasDerivAt_inv_id (f x) Hx)).
Qed.

Lemma HasDerivAt_div (f g : R -> R) (lf lg x : R) :
  g x <> 0 -> HasDerivAt f lf x -> HasDerivAt g lg x ->
  HasDerivAt (fun y => f y / g y) ((lf * g x - f x * lg) / g x ^ 2) x.
Proof.
  intros Hx Hf Hg.
  apply HasDerivAt_congr with (lf * / g x + f x * (- lg / g x ^ 2));
    [field; exact Hx |].
  exact (HasDerivAt_mul f (fun y => / g y) lf _ x Hf (HasDerivAt_inv g lg x Hx Hg)).
Qed.

Lemma HasDerivAt_pow (f : R -> R) (n : nat) (lf x : R) :
  HasDerivAt f lf x -> HasDerivAt (fun y => f y ^ n) (INR n * f x ^ Init.Nat.pred n * lf) x.
Proof.
  intros Hf.
  exact (HasDerivAt_comp f (fun y => y ^ n) lf _ x Hf (derivable_pt_lim_pow (f x) n)).
Qed.

Lemma HasDerivAt_atan (f : R -> R) (lf x : R) :
  HasDerivAt f lf x -> HasDerivAt (fun y => atan (f y)) (/ (1 + f x ^ 2) * lf) x.
Proof.
  intros Hf.
  exact (HasDerivAt_comp f atan lf _ x Hf (derivable_pt_lim_atan (f x))).
Qed.

Lemma HasDerivAt_differentiableAt (f : R -> R) (l x : R) :
  HasDerivAt f l x -> DifferentiableAt f x.
Proof. intros H; exists l; exact H. Qed.

(* Functions whose derivatives agree have the same total derivative. *)
Lemma deriv_ext (f g : R -> R) (x y : R) :
  (forall l, HasDerivAt f l x <-> HasDerivAt g l y) -> deriv f x = deriv g y.
Proof.
  intros E.
  destruct (classic (DifferentiableAt f x)) as [[l Hl] | N].
  - rewrite (HasDerivAt_deriv f l x Hl).
    rewrite (HasDerivAt_deriv g l y (proj1 (E l) Hl)); reflexivity.
  - rewrite (deriv_of_not_differentiable f x N).
    rewrite deriv_of_not_differentiable; [reflexivity |].
    intros [l Hl]; apply N; exists l; apply (proj2 (E l)); exact Hl.
Qed.

(* Translating the variable translates the derivative (Mathlib's deriv_comp_sub_const). *)
Lemma HasDerivAt_comp_sub_const (f : R -> R) (a l x : R) :
  HasDerivAt f l (x - a) -> HasDerivAt (fun y => f (y - a)) l x.
Proof.
  intros H eps Heps.
  destruct (H eps Heps) as [d Hd].
  exists d; intros h Hh0 Hh.
  replace (x + h - a) with (x - a + h) by ring.
  exact (Hd h Hh0 Hh).
Qed.

Lemma deriv_comp_sub_const (f : R -> R) (a x : R) :
  deriv (fun y => f (y - a)) x = deriv f (x - a).
Proof.
  apply deriv_ext; intros l; split; intros H.
  - apply HasDerivAt_ext with (fun z => (fun y => f (y - a)) (z + a));
      [intros z; f_equal; ring |].
    intros eps Heps.
    destruct (H eps Heps) as [d Hd].
    exists d; intros h Hh0 Hh.
    replace (x - a + h + a) with (x + h) by ring.
    replace (x - a + a) with x by ring.
    exact (Hd h Hh0 Hh).
  - exact (HasDerivAt_comp_sub_const f a l x H).
Qed.

(** ** Differentiability on R * R *)

Lemma HasFDerivAt2_ext (F G : R * R -> R) (a b : R) (p : R * R) :
  (forall q, F q = G q) -> HasFDerivAt2 G a b p -> HasFDerivAt2 F a b p.
Proof.
  intros E H eps Heps.
  destruct (H eps Heps) as [d [Hd Hb]].
  exists d; split; [exact Hd |].
  intros h k Hhk; rewrite !E; exact (Hb h k Hhk).
Qed.

Lemma Rmax_abs_nonneg (h k : R) : 0 <= Rmax (Rabs h) (Rabs k).
Proof. eapply Rle_trans; [apply Rabs_pos | apply Rmax_l]. Qed.

Lemma HasFDerivAt2_fst (p : R * R) : HasFDerivAt2 fst 1 0 p.
Proof.
  intros eps Heps; exists 1; split; [lra |].
  intros h k _; simpl.
  replace (fst p + h - fst p - (1 * h + 0 * k)) with 0 by ring.
  rewrite Rabs_R0; apply Rmult_le_pos; [lra | apply Rmax_abs_nonneg].
Qed.

Lemma HasFDerivAt2_snd (p : R * R) : HasFDerivAt2 snd 0 1 p.
Proof.
  intros eps Heps; exists 1; split; [lra |].
  intros h k _; simpl.
  replace (snd p + k - snd p - (0 * h + 1 * k)) with 0 by ring.
  rewrite Rabs_R0; apply Rmult_le_pos; [lra | apply Rmax_abs_nonneg].
Qed.

Lemma HasFDerivAt2_const (c : R) (p : R * R) : HasFDerivAt2 (fun _ => c) 0 0 p.
Proof.
  intros eps Heps; exists 1; split; [lra |].
  intros h k _.
  replace (c - c - (0 * h + 0 * k)) with 0 by ring.
  rewrite Rabs_R0; apply Rmult_le_pos; [lra | apply Rmax_abs_nonneg].
Qed.

Lemma HasFDerivAt2_add (F G : R * R -> R) (a1 b1 a2 b2 : R) (p : R * R) :
  HasFDerivAt2 F a1 b1 p -> HasFDerivAt2 G a2 b2 p ->
  HasFDerivAt2 (fun q => F q + G q) (a1 + a2) (b1 + b2) p.
Proof.
  intros HF HG eps Heps.
  destruct (HF (eps / 2)) as [d1 [Hd1 H1]]; [lra |].
  destruct (HG (eps / 2)) as [d2 [Hd2 H2]]; [lra |].
  exists (Rmin d1 d2); split; [apply Rmin_glb_lt; assumption |].
  intros h k Hhk.
  specialize (H1 h k (Rlt_le_trans _ _ _ Hhk (Rmin_l d1 d2))).
  specialize (H2 h k (Rlt_le_trans _ _ _ Hhk (Rmin_r d1 d2))).
  set (q := (fst p + h, snd p + k)) in *.
  replace (F q + G q - (F p + G p) - ((a1 + a2) * h + (b1 + b2) * k)) with
    ((F q - F p - (a1 * h + b1 * k)) + (G q - G p - (a2 * h + b2 * k))) by ring.
  eapply Rle_trans; [apply Rabs_triang | lra].
Qed.

(* A differentiable function is locally Lipschitz at the point. *)
Lemma HasFDerivAt2_bound (G : R * R -> R) (a b : R) (p : R * R) :
  HasFDerivAt2 G a b p ->
  exists delta, 0 < delta /\ forall h k, Rmax (Rabs h) (Rabs k) < delta ->
    Rabs (G (fst p + h, snd p + k) - G p) <= (Rabs a + Rabs b + 1) * Rmax (Rabs h) (Rabs k).
Proof.
  intros H.
  destruct (H 1 Rlt_0_1) as [d [Hd Hb]].
  exists d; split; [exact Hd |].
  intros h k Hhk.
  specialize (Hb h k Hhk).
  set (q := (fst p + h, snd p + k)) in *.
  set (m := Rmax (Rabs h) (Rabs k)) in *.
  assert (Hh : Rabs h <= m) by apply Rmax_l.
  assert (Hk : Rabs k <= m) by apply Rmax_r.
  replace (G q - G p) with ((G q - G p - (a * h + b * k)) + (a * h + b * k)) by ring.
  eapply Rle_trans; [apply Rabs_triang |].
  assert (Hl : Rabs (a * h + b * k) <= Rabs a * m + Rabs b * m).
  { eapply Rle_trans; [apply Rabs_triang |].
    rewrite !Rabs_mult.
    apply Rplus_le_compat; apply Rmult_le_compat_l; auto using Rabs_pos. }
  lra.
Qed.

(* The chain rule for a function of one variable after a function on R * R. *)
Lemma HasFDerivAt2_comp (phi : R -> R) (G : R * R -> R) (l a b : R) (p : R * R) :
  HasDerivAt phi l (G p) -> HasFDerivAt2 G a b p ->
  HasFDerivAt2 (fun q => phi (G q)) (l * a) (l * b) p.
Proof.
  intros Hphi HG eps Heps.
  set (C := Rabs a + Rabs b + 1).
  assert (HC : 0 < C) by (unfold C; pose proof (Rabs_pos a); pose proof (Rabs_pos b); lra).
  assert (HL : 0 < Rabs l + 1) by (pose proof (Rabs_pos l); lra).
  destruct (Hphi (eps / (2 * C))) as [dphi Hdphi]; [apply Rdiv_lt_0_compat; lra |].
  set (e2 := Rmin 1 (eps / (2 * (Rabs l + 1)))).
  assert (He2 : 0 < e2) by (apply Rmin_glb_lt; [lra | apply Rdiv_lt_0_compat; lra]).
  destruct (HG e2 He2) as [dG [HdG HGb]].
  destruct (HasFDerivAt2_bound G a b p HG) as [dB [HdB HB]].
  assert (Hdphi0 : 0 < dphi / C) by (apply Rdiv_lt_0_compat; [apply cond_pos | exact HC]).
  exists (Rmin (Rmin dG dB) (dphi / C)); split.
  { apply Rmin_glb_lt; [apply Rmin_glb_lt |]; assumption. }
  intros h k Hhk.
  set (m := Rmax (Rabs h) (Rabs k)) in *.
  assert (Hm : 0 <= m) by apply Rmax_abs_nonneg.
  assert (HmG : m < dG) by
    (eapply Rlt_le_trans; [exact Hhk |]; eapply Rle_trans; apply Rmin_l).
  assert (HmB : m < dB) by
    (eapply Rlt_le_trans; [exact Hhk |]; eapply Rle_trans; [apply Rmin_l | apply Rmin_r]).
  assert (Hmphi : m < dphi / C) by (eapply Rlt_le_trans; [exact Hhk | apply Rmin_r]).
  set (q := (fst p + h, snd p + k)) in *.
  set (u := G q - G p).
  assert (Hu : Rabs u <= C * m) by exact (HB h k HmB).
  assert (Hr : Rabs (G q - G p - (a * h + b * k)) <= e2 * m) by exact (HGb h k HmG).
  assert (Hphiu : Rabs (phi (G p + u) - phi (G p) - l * u) <= eps / (2 * C) * Rabs u).
  { destruct (Req_dec u 0) as [E | E].
    - rewrite E, Rplus_0_r.
      replace (phi (G p) - phi (G p) - l * 0) with 0 by ring.
      rewrite Rabs_R0, Rmult_0_r; apply Rle_refl.
    - assert (Hu' : Rabs u < dphi).
      { apply Rle_lt_trans with (C * m); [exact Hu |].
        replace (pos dphi) with (C * (dphi / C)) by (field; lra).
        apply Rmult_lt_compat_l; assumption. }
      specialize (Hdphi u E Hu').
      replace (phi (G p + u) - phi (G p) - l * u) with
        (((phi (G p + u) - phi (G p)) / u - l) * u) by (field; exact E).
      rewrite Rabs_mult.
      apply Rmult_le_compat_r; [apply Rabs_pos | lra]. }
  replace (G p + u) with (G q) in Hphiu by (unfold u; ring).
  replace (phi (G q) - phi (G p) - (l * a * h + l * b * k)) with
    ((phi (G q) - phi (G p) - l * u) + l * (G q - G p - (a * h + b * k))) by (unfold u; ring).
  eapply Rle_trans; [apply Rabs_triang |].
  rewrite Rabs_mult.
  assert (H1 : eps / (2 * C) * Rabs u <= eps / 2 * m).
  { apply Rle_trans with (eps / (2 * C) * (C * m)).
    - apply Rmult_le_compat_l; [apply Rlt_le, Rdiv_lt_0_compat; lra | exact Hu].
    - right; field; lra. }
  assert (H2 : Rabs l * Rabs (G q - G p - (a * h + b * k)) <= eps / 2 * m).
  { apply Rle_trans with (Rabs l * (e2 * m)).
    - apply Rmult_le_compat_l; [apply Rabs_pos | exact Hr].
    - assert (He2' : e2 <= eps / (2 * (Rabs l + 1))) by apply Rmin_r.
      apply Rle_trans with (Rabs l * (eps / (2 * (Rabs l + 1)) * m)).
      + apply Rmult_le_compat_l; [apply Rabs_pos |].
        apply Rmult_le_compat_r; assumption.
      + replace (Rabs l * (eps / (2 * (Rabs l + 1)) * m)) with
          (eps / 2 * m * (Rabs l / (Rabs l + 1))) by (field; lra).
        rewrite <- (Rmult_1_r (eps / 2 * m)) at 2.
        apply Rmult_le_compat_l; [apply Rmult_le_pos; lra |].
        apply Rmult_le_reg_r with (Rabs l + 1); [exact HL |].
        unfold Rdiv; rewrite Rmult_assoc, Rinv_l by lra; lra. }
  lra.
Qed.

Lemma HasFDerivAt2_congr (G : R * R -> R) (a b a' b' : R) (p : R * R) :
  a = a' -> b = b' -> HasFDerivAt2 G a b p -> HasFDerivAt2 G a' b' p.
Proof. intros <- <-; exact (fun H => H). Qed.

Lemma DifferentiableAt2_fst (p : R * R) : DifferentiableAt2 fst p.
Proof. exists 1, 0; apply HasFDerivAt2_fst. Qed.

Lemma DifferentiableAt2_snd (p : R * R) : DifferentiableAt2 snd p.
Proof. exists 0, 1; apply HasFDerivAt2_snd. Qed.

Lemma DifferentiableAt2_const (c : R) (p : R * R) : DifferentiableAt2 (fun _ => c) p.
Proof. exists 0, 0; apply HasFDerivAt2_const. Qed.

Lemma DifferentiableAt2_ext (F G : R * R -> R) (p : R * R) :
  (forall q, F q = G q) -> DifferentiableAt2 G p -> DifferentiableAt2 F p.
Proof.
  intros E [a [b H]]; exists a, b; exact (HasFDerivAt2_ext F G a b p E H).
Qed.

Lemma DifferentiableAt2_add (F G : R * R -> R) (p : R * R) :
  DifferentiableAt2 F p -> DifferentiableAt2 G p -> DifferentiableAt2 (fun q => F q + G q) p.
Proof.
  intros [a1 [b1 H1]] [a2 [b2 H2]].
  exists (a1 + a2), (b1 + b2); exact (HasFDerivAt2_add F G a1 b1 a2 b2 p H1 H2).
Qed.

Lemma DifferentiableAt2_comp (phi : R -> R) (G : R * R -> R) (p : R * R) :
  DifferentiableAt phi (G p) -> DifferentiableAt2 G p ->
  DifferentiableAt2 (fun q => phi (G q)) p.
Proof.
  intros [l Hl] [a [b H]].
  exists (l * a), (l * b); exact (HasFDerivAt2_comp phi G l a b p Hl H).
Qed.

Lemma DifferentiableAt2_neg (G : R * R -> R) (p : R * R) :
  DifferentiableAt2 G p -> DifferentiableAt2 (fun q => - G q) p.
Proof.
  intros H; apply (DifferentiableAt2_comp (fun y => - y) G p); [| exact H].
  exists (-1).
  apply HasDerivAt_congr with (- 1); [reflexivity |].
  apply HasDerivAt_neg, HasDerivAt_id.
Qed.

Lemma DifferentiableAt2_sub (F G : R * R -> R) (p : R * R) :
  DifferentiableAt2 F p -> DifferentiableAt2 G p -> DifferentiableAt2 (fun q => F q - G q) p.
Proof.
  intros HF HG.
  apply (DifferentiableAt2_add F (fun q => - G q) p HF (DifferentiableAt2_neg G p HG)).
Qed.

Lemma DifferentiableAt2_const_mul (c : R) (G : R * R -> R) (p : R * R) :
  DifferentiableAt2 G p -> DifferentiableAt2 (fun q => c * G q) p.
Proof.
  intros H; apply (DifferentiableAt2_comp (fun y => c * y) G p); [| exact H].
  exists (c * 1); apply HasDerivAt_const_mul, HasDerivAt_id.
Qed.

Lemma DifferentiableAt2_sq (G : R * R -> R) (p : R * R) :
  DifferentiableAt2 G p -> DifferentiableAt2 (fun q => G q * G q) p.
Proof.
  intros H; apply (DifferentiableAt2_comp (fun y => y * y) G p); [| exact H].
  exists (1 * G p + G p * 1); apply HasDerivAt_mul; apply HasDerivAt_id.
Qed.

(* Products, by polarization: F G = ((F + G)^2 - (F - G)^2) / 4. *)
Lemma DifferentiableAt2_mul (F G : R * R -> R) (p : R * R) :
  DifferentiableAt2 F p -> DifferentiableAt2 G p -> DifferentiableAt2 (fun q => F q * G q) p.
Proof.
  intros HF HG.
  apply DifferentiableAt2_ext with
    (fun q => / 4 * ((F q + G q) * (F q + G q) - (F q - G q) * (F q - G q)));
    [intros q; field |].
  apply DifferentiableAt2_const_mul, DifferentiableAt2_sub;
    apply DifferentiableAt2_sq; [apply DifferentiableAt2_add | apply DifferentiableAt2_sub];
    assumption.
Qed.

Lemma DifferentiableAt2_inv (G : R * R -> R) (p : R * R) :
  G p <> 0 -> DifferentiableAt2 G p -> DifferentiableAt2 (fun q => / G q) p.
Proof.
  intros Hp H; apply (DifferentiableAt2_comp (fun y => / y) G p); [| exact H].
  exists (- / G p ^ 2); exact (HasDerivAt_inv_id (G p) Hp).
Qed.

Lemma DifferentiableAt2_div (F G : R * R -> R) (p : R * R) :
  G p <> 0 -> DifferentiableAt2 F p -> DifferentiableAt2 G p ->
  DifferentiableAt2 (fun q => F q / G q) p.
Proof.
  intros Hp HF HG.
  exact (DifferentiableAt2_mul F (fun q => / G q) p HF (DifferentiableAt2_inv G p Hp HG)).
Qed.

Lemma DifferentiableAt2_pow (G : R * R -> R) (n : nat) (p : R * R) :
  DifferentiableAt2 G p -> DifferentiableAt2 (fun q => G q ^ n) p.
Proof.
  intros H; induction n as [| n IH].
  - apply DifferentiableAt2_ext with (fun _ => 1); [reflexivity | apply DifferentiableAt2_const].
  - exact (DifferentiableAt2_mul G (fun q => G q ^ n) p H IH).
Qed.

(* Composition with the translation (x, t) |-> (x - x0, t) of space. *)
Lemma HasFDerivAt2_comp_sub_fst (F : R * R -> R) (x0 a b x t : R) :
  HasFDerivAt2 F a b (x - x0, t) ->
  HasFDerivAt2 (fun q => F (fst q - x0, snd q)) a b (x, t).
Proof.
  intros H eps Heps.
  destruct (H eps Heps) as [d [Hd Hb]].
  exists d; split; [exact Hd |].
  intros h k Hhk; simpl.
  replace (x + h - x0) with (x - x0 + h) by ring.
  exact (Hb h k Hhk).
Qed.

Lemma DifferentiableAt2_comp_sub_fst (F : R * R -> R) (x0 x t : R) :
  DifferentiableAt2 F (x - x0, t) ->
  DifferentiableAt2 (fun q => F (fst q - x0, snd q)) (x, t).
Proof.
  intros [a [b H]]; exists a, b; exact (HasFDerivAt2_comp_sub_fst F x0 a b x t H).
Qed.

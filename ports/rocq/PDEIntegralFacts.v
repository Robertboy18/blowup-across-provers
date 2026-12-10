(* Facts about the Henstock-Kurzweil integral of PDEIntegral.v: Cousin's lemma, uniqueness of
   the integral, linearity, monotonicity, changes at one point, additivity over adjacent
   intervals, the fundamental theorem of calculus, integrability of continuous functions, and
   the evaluation of [integral], [set_integral] and [HasHilbertPV] through antiderivatives. *)
From Stdlib Require Import Reals Lra Lia List Classical_Prop FunctionalExtensionality.
From PDEPort Require Import PDEBase PDEIntegral PDEPrelude PDECalculus.
Import ListNotations.
Open Scope R_scope.

(** ** Tagged partitions and Riemann sums *)

Lemma tagged_partition_le (a b : R) (P : list (R * R)) : tagged_partition a b P -> a <= b.
Proof.
  revert a; induction P as [| [t x] P IH]; intros a HP; simpl in HP.
  - lra.
  - destruct HP as [H1 [H2 H3]]; specialize (IH x H3); lra.
Qed.

(* Riemann sums only see the function on [[a, b]]. *)
Lemma riemann_sum_ext (f g : R -> R) (a b : R) (P : list (R * R)) :
  (forall t, a <= t <= b -> f t = g t) -> tagged_partition a b P ->
  riemann_sum f a P = riemann_sum g a P.
Proof.
  revert a; induction P as [| [t x] P IH]; intros a E HP; simpl in *; [reflexivity |].
  destruct HP as [H1 [H2 H3]].
  pose proof (tagged_partition_le x b P H3).
  rewrite (E t) by lra.
  rewrite (IH x); [reflexivity | | exact H3].
  intros s Hs; apply E; lra.
Qed.

Lemma riemann_sum_plus (f g : R -> R) (a : R) (P : list (R * R)) :
  riemann_sum (fun t => f t + g t) a P = riemann_sum f a P + riemann_sum g a P.
Proof.
  revert a; induction P as [| [t x] P IH]; intros a; simpl; [ring |].
  rewrite IH; ring.
Qed.

Lemma riemann_sum_scal (c : R) (f : R -> R) (a : R) (P : list (R * R)) :
  riemann_sum (fun t => c * f t) a P = c * riemann_sum f a P.
Proof.
  revert a; induction P as [| [t x] P IH]; intros a; simpl; [ring |].
  rewrite IH; ring.
Qed.

Lemma riemann_sum_zero (a : R) (P : list (R * R)) : riemann_sum (fun _ => 0) a P = 0.
Proof.
  revert a; induction P as [| [t x] P IH]; intros a; simpl; [reflexivity |].
  rewrite IH; ring.
Qed.

Lemma riemann_sum_le (f g : R -> R) (a b : R) (P : list (R * R)) :
  (forall t, a <= t <= b -> f t <= g t) -> tagged_partition a b P ->
  riemann_sum f a P <= riemann_sum g a P.
Proof.
  revert a; induction P as [| [t x] P IH]; intros a E HP; simpl in *; [lra |].
  destruct HP as [H1 [H2 H3]].
  pose proof (tagged_partition_le x b P H3).
  apply Rplus_le_compat.
  - apply Rmult_le_compat_r; [lra | apply E; lra].
  - apply (IH x); [intros s Hs; apply E; lra | exact H3].
Qed.

Lemma gauge_fine_mono (d1 d2 : R -> R) (a : R) (P : list (R * R)) :
  (forall t, d1 t <= d2 t) -> gauge_fine d1 a P -> gauge_fine d2 a P.
Proof.
  revert a; induction P as [| [t x] P IH]; intros a E HP; simpl in *; [exact I |].
  destruct HP as [H1 [H2 H3]]; pose proof (E t).
  split; [lra | split; [lra | exact (IH x E H3)]].
Qed.

(* A gauge with a property that survives shrinking, chosen without the axiom of choice: half of
   the supremum of the admissible values up to 1. *)
Lemma gauge_select (Q : R -> R -> Prop) :
  (forall t d d', 0 < d' -> d' <= d -> Q t d -> Q t d') ->
  (forall t, exists d, 0 < d /\ Q t d) ->
  exists g : R -> R, forall t, 0 < g t /\ Q t (g t).
Proof.
  intros Hmono Hex.
  pose (S := fun t d => 0 < d /\ d <= 1 /\ Q t d).
  assert (Hb : forall t, bound (S t)) by (intros t; exists 1; intros d [_ [Hd _]]; exact Hd).
  assert (Hi : forall t, exists d, S t d).
  { intros t; destruct (Hex t) as [d [Hd HQ]].
    assert (Hm : 0 < Rmin d 1) by (apply Rmin_glb_lt; lra).
    exists (Rmin d 1); split; [exact Hm | split; [apply Rmin_r |]].
    apply (Hmono t d); [exact Hm | apply Rmin_l | exact HQ]. }
  exists (fun t => proj1_sig (completeness (S t) (Hb t) (Hi t)) / 2).
  intros t.
  destruct (completeness (S t) (Hb t) (Hi t)) as [s [Hub Hlub]]; simpl.
  destruct (Hi t) as [d0 Hd0].
  assert (Hs : 0 < s) by (pose proof (Hub d0 Hd0); destruct Hd0 as [H0 _]; lra).
  destruct (classic (exists d, S t d /\ s / 2 < d)) as [[d [[Hd [_ HQd]] Hlt]] | Hn].
  - split; [lra |]; apply (Hmono t d); [lra | lra | exact HQd].
  - exfalso.
    assert (Hu : is_upper_bound (S t) (s / 2)).
    { intros d Hd; destruct (Rle_or_lt d (s / 2)) as [Hle | Hlt]; [exact Hle |].
      exfalso; apply Hn; exists d; split; assumption. }
    pose proof (Hlub (s / 2) Hu); lra.
Qed.

Lemma partition_snoc (d : R -> R) (a y t z : R) (P : list (R * R)) :
  tagged_partition a y P -> gauge_fine d a P -> y <= t -> t <= z -> t - d t < y ->
  z < t + d t ->
  tagged_partition a z (P ++ [(t, z)]) /\ gauge_fine d a (P ++ [(t, z)]).
Proof.
  revert a; induction P as [| [s x] P IH]; intros a HP HF H1 H2 H3 H4; simpl in *.
  - subst a; split; [split; [lra | split; [lra | reflexivity]] |].
    split; [lra | split; [lra | exact I]].
  - destruct HP as [Ha [Hb Hc]]; destruct HF as [Fa [Fb Fc]].
    destruct (IH x Hc Fc H1 H2 H3 H4) as [IH1 IH2].
    split; [split; [exact Ha | split; [exact Hb | exact IH1]] |].
    split; [exact Fa | split; [exact Fb | exact IH2]].
Qed.

(* Cousin's lemma: every gauge has a fine tagged partition. *)
Lemma cousin (d : R -> R) (a b : R) :
  (forall x, 0 < d x) -> a <= b -> exists P, tagged_partition a b P /\ gauge_fine d a P.
Proof.
  intros Hd Hab.
  pose (E := fun y => a <= y <= b /\ exists P, tagged_partition a y P /\ gauge_fine d a P).
  assert (Ea : E a) by (split; [lra | exists []; split; [reflexivity | exact I]]).
  assert (HEb : bound E) by (exists b; intros y [[_ Hy] _]; exact Hy).
  destruct (completeness E HEb (ex_intro _ a Ea)) as [s [Hub Hlub]].
  assert (Has : a <= s) by (apply Hub; exact Ea).
  assert (Hsb : s <= b) by (apply Hlub; intros y [[_ Hy] _]; exact Hy).
  pose proof (Hd s) as Hds.
  assert (Hy : exists y, E y /\ s - d s < y).
  { apply NNPP; intros Hn.
    assert (Hu : is_upper_bound E (s - d s)).
    { intros y Hy; destruct (Rle_or_lt y (s - d s)) as [H | H]; [exact H |].
      exfalso; apply Hn; exists y; split; assumption. }
    pose proof (Hlub _ Hu); lra. }
  destruct Hy as [y [Ey Hy]].
  pose proof (Hub y Ey) as Hys.
  destruct Ey as [[Hay Hyb] [P [HP HF]]].
  destruct (Rle_or_lt b (s + d s / 2)) as [Hb | Hb].
  - exists (P ++ [(s, b)]).
    apply (partition_snoc d a y s b P HP HF); lra.
  - exfalso.
    assert (HE : E (s + d s / 2)).
    { split; [lra |].
      exists (P ++ [(s, s + d s / 2)]).
      apply (partition_snoc d a y s (s + d s / 2) P HP HF); lra. }
    pose proof (Hub _ HE); lra.
Qed.

(** ** Uniqueness and the value of the integral *)

Lemma HKint_unique (f : R -> R) (a b I J : R) :
  a <= b -> HKint f a b I -> HKint f a b J -> I = J.
Proof.
  intros Hab HI HJ.
  apply NNPP; intros Hne.
  assert (He : 0 < Rabs (I - J) / 2).
  { apply Rdiv_lt_0_compat; [apply Rabs_pos_lt; intros E; apply Hne; lra | lra]. }
  destruct (HI _ He) as [d1 [Hd1 H1]].
  destruct (HJ _ He) as [d2 [Hd2 H2]].
  destruct (cousin (fun x => Rmin (d1 x) (d2 x)) a b) as [P [HP HF]];
    [intros x; apply Rmin_glb_lt; auto | exact Hab |].
  specialize (H1 P HP (gauge_fine_mono _ _ a P (fun x => Rmin_l _ _) HF)).
  specialize (H2 P HP (gauge_fine_mono _ _ a P (fun x => Rmin_r _ _) HF)).
  assert (Rabs (I - J) < 2 * (Rabs (I - J) / 2)).
  { replace (I - J) with (- (riemann_sum f a P - I) + (riemann_sum f a P - J)) at 1 by ring.
    eapply Rle_lt_trans; [apply Rabs_triang |]; rewrite Rabs_Ropp; lra. }
  lra.
Qed.

Lemma HKval_eq (f : R -> R) (a b I : R) : a <= b -> HKint f a b I -> HKval f a b = I.
Proof.
  intros Hab HI; unfold HKval; apply R_iota_spec; [exact HI |].
  intros J HJ; exact (HKint_unique f a b J I Hab HJ HI).
Qed.

Lemma HKval_spec (f : R -> R) (a b : R) :
  a <= b -> HKintegrable f a b -> HKint f a b (HKval f a b).
Proof. intros Hab [I HI]; rewrite (HKval_eq f a b I Hab HI); exact HI. Qed.

(** ** Linearity, monotonicity and changes at one point *)

Lemma HKint_eq_val (f : R -> R) (a b I J : R) : I = J -> HKint f a b I -> HKint f a b J.
Proof. intros <-; exact (fun H => H). Qed.

Lemma HKint_ext (f g : R -> R) (a b I : R) :
  (forall t, a <= t <= b -> f t = g t) -> HKint g a b I -> HKint f a b I.
Proof.
  intros E H eps Heps; destruct (H eps Heps) as [d [Hd Hb]].
  exists d; split; [exact Hd |]; intros P HP HF.
  rewrite (riemann_sum_ext f g a b P E HP); exact (Hb P HP HF).
Qed.

Lemma HKint_zero (a b : R) : HKint (fun _ => 0) a b 0.
Proof.
  intros eps Heps; exists (fun _ => 1); split; [intros; lra |].
  intros P _ _; rewrite riemann_sum_zero, Rminus_0_r, Rabs_R0; exact Heps.
Qed.

Lemma HKint_plus (f g : R -> R) (a b I J : R) :
  HKint f a b I -> HKint g a b J -> HKint (fun t => f t + g t) a b (I + J).
Proof.
  intros Hf Hg eps Heps.
  destruct (Hf (eps / 2)) as [d1 [Hd1 H1]]; [lra |].
  destruct (Hg (eps / 2)) as [d2 [Hd2 H2]]; [lra |].
  exists (fun x => Rmin (d1 x) (d2 x)); split; [intros x; apply Rmin_glb_lt; auto |].
  intros P HP HF.
  specialize (H1 P HP (gauge_fine_mono _ _ a P (fun x => Rmin_l _ _) HF)).
  specialize (H2 P HP (gauge_fine_mono _ _ a P (fun x => Rmin_r _ _) HF)).
  rewrite riemann_sum_plus.
  replace (riemann_sum f a P + riemann_sum g a P - (I + J)) with
    ((riemann_sum f a P - I) + (riemann_sum g a P - J)) by ring.
  eapply Rle_lt_trans; [apply Rabs_triang | lra].
Qed.

Lemma HKint_scal (c : R) (f : R -> R) (a b I : R) :
  HKint f a b I -> HKint (fun t => c * f t) a b (c * I).
Proof.
  intros Hf eps Heps.
  assert (Hc : 0 < Rabs c + 1) by (pose proof (Rabs_pos c); lra).
  destruct (Hf (eps / (Rabs c + 1))) as [d [Hd H]]; [apply Rdiv_lt_0_compat; lra |].
  exists d; split; [exact Hd |]; intros P HP HF.
  specialize (H P HP HF).
  rewrite riemann_sum_scal.
  replace (c * riemann_sum f a P - c * I) with (c * (riemann_sum f a P - I)) by ring.
  rewrite Rabs_mult.
  apply Rle_lt_trans with ((Rabs c + 1) * Rabs (riemann_sum f a P - I)).
  - apply Rmult_le_compat_r; [apply Rabs_pos | lra].
  - replace eps with ((Rabs c + 1) * (eps / (Rabs c + 1))) by (field; lra).
    apply Rmult_lt_compat_l; assumption.
Qed.

Lemma HKint_minus (f g : R -> R) (a b I J : R) :
  HKint f a b I -> HKint g a b J -> HKint (fun t => f t - g t) a b (I - J).
Proof.
  intros Hf Hg.
  replace (I - J) with (I + -1 * J) by ring.
  apply HKint_ext with (fun t => f t + -1 * g t); [intros t _; ring |].
  apply HKint_plus; [exact Hf | apply HKint_scal; exact Hg].
Qed.

Lemma HKint_le (f g : R -> R) (a b I J : R) :
  a <= b -> (forall t, a <= t <= b -> f t <= g t) -> HKint f a b I -> HKint g a b J -> I <= J.
Proof.
  intros Hab E Hf Hg.
  apply Rnot_lt_le; intros Hlt.
  assert (He : 0 < (I - J) / 2) by lra.
  destruct (Hf _ He) as [d1 [Hd1 H1]].
  destruct (Hg _ He) as [d2 [Hd2 H2]].
  destruct (cousin (fun x => Rmin (d1 x) (d2 x)) a b) as [P [HP HF]];
    [intros x; apply Rmin_glb_lt; auto | exact Hab |].
  specialize (H1 P HP (gauge_fine_mono _ _ a P (fun x => Rmin_l _ _) HF)).
  specialize (H2 P HP (gauge_fine_mono _ _ a P (fun x => Rmin_r _ _) HF)).
  pose proof (riemann_sum_le f g a b P E HP).
  apply Rabs_def2 in H1; apply Rabs_def2 in H2.
  destruct H1, H2; lra.
Qed.

(* The indicator of the point c, for counting the tags equal to c. *)
Definition point_ind (c t : R) : R := if pdec (t = c) then 1 else 0.

Lemma riemann_sum_point_ind (c : R) (d : R -> R) (a b : R) (P : list (R * R)) :
  tagged_partition a b P -> gauge_fine d a P ->
  0 <= riemann_sum (point_ind c) a P <= Rmax 0 (c + d c - Rmax a (c - d c)).
Proof.
  revert a; induction P as [| [t x] P IH]; intros a HP HF; simpl in HP, HF |- *.
  - split; [lra | apply Rmax_l].
  - destruct HP as [H1 [H2 H3]]; destruct HF as [F1 [F2 F3]].
    destruct (IH x H3 F3) as [IH1 IH2].
    destruct (pdec (t = c)) as [-> | Htc].
    + assert (Hp : point_ind c c = 1)
        by (unfold point_ind; destruct (pdec (c = c)) as [_ | N]; [reflexivity | contradiction]).
      rewrite Hp.
      split; [lra |].
      assert (E1 : Rmax x (c - d c) = x) by (apply Rmax_left; lra).
      assert (E2 : Rmax a (c - d c) = a) by (apply Rmax_left; lra).
      rewrite E1 in IH2; rewrite E2.
      rewrite Rmax_right in IH2 by lra; rewrite Rmax_right by lra.
      lra.
    + assert (Hp : point_ind c t = 0)
        by (unfold point_ind; destruct (pdec (t = c)) as [E | _]; [contradiction | reflexivity]).
      rewrite Hp.
      split; [lra |].
      replace (0 * (x - a) + riemann_sum (point_ind c) x P) with
        (riemann_sum (point_ind c) x P) by ring.
      eapply Rle_trans; [exact IH2 |].
      apply Rmax_lub; [apply Rmax_l |].
      eapply Rle_trans; [| apply Rmax_r].
      assert (Rmax a (c - d c) <= Rmax x (c - d c)).
      { apply Rmax_lub; [eapply Rle_trans; [| apply Rmax_l]; lra | apply Rmax_r]. }
      lra.
Qed.

Lemma riemann_sum_change_point (f g : R -> R) (a b c : R) (P : list (R * R)) :
  (forall t, a <= t <= b -> t <> c -> f t = g t) -> tagged_partition a b P ->
  riemann_sum f a P - riemann_sum g a P = (f c - g c) * riemann_sum (point_ind c) a P.
Proof.
  revert a; induction P as [| [t x] P IH]; intros a E HP; simpl in HP |- *; [ring |].
  destruct HP as [H1 [H2 H3]].
  pose proof (tagged_partition_le x b P H3).
  assert (IH' : riemann_sum f x P - riemann_sum g x P =
                (f c - g c) * riemann_sum (point_ind c) x P).
  { apply IH; [intros s Hs Hsc; apply E; [lra | exact Hsc] | exact H3]. }
  assert (Ht : f t - g t = (f c - g c) * point_ind c t).
  { unfold point_ind; destruct (pdec (t = c)) as [-> | Htc]; [ring |].
    rewrite (E t) by first [exact Htc | lra]; ring. }
  replace (f t * (x - a) + riemann_sum f x P - (g t * (x - a) + riemann_sum g x P)) with
    ((f t - g t) * (x - a) + (riemann_sum f x P - riemann_sum g x P)) by ring.
  rewrite Ht, IH'; ring.
Qed.

(* Changing a function at one point changes neither its integrability nor its integral. *)
Lemma HKint_point (f g : R -> R) (a b c I : R) :
  (forall t, a <= t <= b -> t <> c -> f t = g t) -> HKint g a b I -> HKint f a b I.
Proof.
  intros E Hg eps Heps.
  destruct (Hg (eps / 2)) as [d [Hd H]]; [lra |].
  pose (D := Rabs (f c - g c) + 1).
  assert (HD : 0 < D) by (unfold D; pose proof (Rabs_pos (f c - g c)); lra).
  pose (d' := fun t => if pdec (t = c) then Rmin (d t) (eps / (4 * D)) else d t).
  assert (Hd' : forall t, 0 < d' t).
  { intros t; unfold d'; destruct (pdec (t = c)); [| apply Hd].
    apply Rmin_glb_lt; [apply Hd | apply Rdiv_lt_0_compat; lra]. }
  assert (Hle : forall t, d' t <= d t).
  { intros t; unfold d'; destruct (pdec (t = c)); [apply Rmin_l | lra]. }
  assert (Hdc : d' c <= eps / (4 * D)).
  { unfold d'; destruct (pdec (c = c)) as [_ | N]; [apply Rmin_r | contradiction]. }
  exists d'; split; [exact Hd' |]; intros P HP HF.
  specialize (H P HP (gauge_fine_mono d' d a P Hle HF)).
  pose proof (riemann_sum_change_point f g a b c P E HP) as Hc.
  destruct (riemann_sum_point_ind c d' a b P HP HF) as [H0 H1].
  assert (HS : riemann_sum (point_ind c) a P <= eps / (2 * D)).
  { eapply Rle_trans; [exact H1 |].
    apply Rmax_lub; [apply Rlt_le, Rdiv_lt_0_compat; lra |].
    pose proof (Rmax_r a (c - d' c)).
    replace (eps / (2 * D)) with (2 * (eps / (4 * D))) by (field; lra).
    lra. }
  assert (HM : Rabs (f c - g c) * riemann_sum (point_ind c) a P <= eps / 2).
  { apply Rle_trans with (D * (eps / (2 * D))).
    - apply Rmult_le_compat; [apply Rabs_pos | exact H0 | unfold D; lra | exact HS].
    - right; field; lra. }
  replace (riemann_sum f a P - I) with
    ((riemann_sum g a P - I) + (f c - g c) * riemann_sum (point_ind c) a P) by lra.
  eapply Rle_lt_trans; [apply Rabs_triang |].
  rewrite Rabs_mult, (Rabs_pos_eq (riemann_sum (point_ind c) a P)) by exact H0.
  lra.
Qed.

(** ** Additivity over adjacent intervals *)

(* A fine partition of [[a, c]] for a gauge that keeps intervals tagged off b away from b
   splits at b. *)
Lemma partition_split (f d : R -> R) (a b c : R) (P : list (R * R)) :
  (forall t, 0 < d t) -> (forall t, t <> b -> d t <= Rabs (t - b)) ->
  a <= b -> b <= c -> tagged_partition a c P -> gauge_fine d a P ->
  exists P1 P2, tagged_partition a b P1 /\ gauge_fine d a P1 /\
    tagged_partition b c P2 /\ gauge_fine d b P2 /\
    riemann_sum f a P = riemann_sum f a P1 + riemann_sum f b P2.
Proof.
  intros Hd Hb; revert a; induction P as [| [t x] P IH]; intros a Hab Hbc HP HF;
    simpl in HP, HF.
  - exists [], []; simpl.
    split; [lra | split; [exact I | split; [lra | split; [exact I | ring]]]].
  - destruct HP as [H1 [H2 H3]]; destruct HF as [F1 [F2 F3]].
    destruct (Rle_or_lt x b) as [Hxb | Hxb].
    + destruct (IH x Hxb Hbc H3 F3) as [P1 [P2 [A1 [A2 [A3 [A4 A5]]]]]].
      exists ((t, x) :: P1), P2; simpl.
      split; [split; [exact H1 | split; [exact H2 | exact A1]] |].
      split; [split; [exact F1 | split; [exact F2 | exact A2]] |].
      split; [exact A3 | split; [exact A4 | rewrite A5; ring]].
    + destruct (pdec (t = b)) as [-> | Htb].
      * exists [(b, b)], ((b, x) :: P); simpl.
        pose proof (Hd b).
        split; [split; [lra | split; [lra | reflexivity]] |].
        split; [split; [exact F1 | split; [lra | exact I]] |].
        split; [split; [lra | split; [lra | exact H3]] |].
        split; [split; [lra | split; [exact F2 | exact F3]] | ring].
      * exfalso; pose proof (Hb t Htb) as Hdt.
        destruct (Rle_or_lt t b) as [Htb' | Htb'].
        -- rewrite Rabs_left1 in Hdt by lra; lra.
        -- rewrite Rabs_pos_eq in Hdt by lra; lra.
Qed.

Lemma HKint_chasles (f : R -> R) (a b c I J : R) :
  a <= b -> b <= c -> HKint f a b I -> HKint f b c J -> HKint f a c (I + J).
Proof.
  intros Hab Hbc HI HJ eps Heps.
  destruct (HI (eps / 2)) as [d1 [Hd1 H1]]; [lra |].
  destruct (HJ (eps / 2)) as [d2 [Hd2 H2]]; [lra |].
  pose (d := fun t => if pdec (t = b) then Rmin (d1 t) (d2 t)
                      else Rmin (Rmin (d1 t) (d2 t)) (Rabs (t - b))).
  assert (Hd : forall t, 0 < d t).
  { intros t; unfold d; destruct (pdec (t = b)) as [_ | Htb].
    - apply Rmin_glb_lt; auto.
    - apply Rmin_glb_lt; [apply Rmin_glb_lt; auto |].
      apply Rabs_pos_lt; intros E; apply Htb; lra. }
  assert (Hdb : forall t, t <> b -> d t <= Rabs (t - b)).
  { intros t Htb; unfold d; destruct (pdec (t = b)) as [E | _]; [contradiction | apply Rmin_r]. }
  assert (Hd1' : forall t, d t <= d1 t).
  { intros t; unfold d; destruct (pdec (t = b)); [apply Rmin_l |].
    eapply Rle_trans; apply Rmin_l. }
  assert (Hd2' : forall t, d t <= d2 t).
  { intros t; unfold d; destruct (pdec (t = b)); [apply Rmin_r |].
    eapply Rle_trans; [apply Rmin_l | apply Rmin_r]. }
  exists d; split; [exact Hd |].
  intros P HP HF.
  destruct (partition_split f d a b c P Hd Hdb Hab Hbc HP HF)
    as [P1 [P2 [A1 [A2 [A3 [A4 A5]]]]]].
  specialize (H1 P1 A1 (gauge_fine_mono d d1 a P1 Hd1' A2)).
  specialize (H2 P2 A3 (gauge_fine_mono d d2 b P2 Hd2' A4)).
  rewrite A5.
  replace (riemann_sum f a P1 + riemann_sum f b P2 - (I + J)) with
    ((riemann_sum f a P1 - I) + (riemann_sum f b P2 - J)) by ring.
  eapply Rle_lt_trans; [apply Rabs_triang | lra].
Qed.

(** ** The fundamental theorem of calculus *)

(* A function differentiable on [[a, b]] integrates its derivative (straddle lemma). *)
Lemma HKint_FTC (F f : R -> R) (a b : R) :
  a <= b -> (forall t, a <= t <= b -> HasDerivAt F (f t) t) -> HKint f a b (F b - F a).
Proof.
  intros Hab HF eps Heps.
  pose (e := eps / (b - a + 1)).
  assert (He : 0 < e) by (apply Rdiv_lt_0_compat; lra).
  pose (Q := fun t d => a <= t <= b -> forall y, Rabs (y - t) < d ->
                          Rabs (F y - F t - f t * (y - t)) <= e * Rabs (y - t)).
  assert (Hmono : forall t d d', 0 < d' -> d' <= d -> Q t d -> Q t d').
  { intros t d d' _ Hd' HQ Ht y Hy; apply HQ; [exact Ht | lra]. }
  assert (Hex : forall t, exists d, 0 < d /\ Q t d).
  { intros t.
    destruct (classic (a <= t <= b)) as [Ht | Ht];
      [| exists 1; split; [lra | intros H; contradiction]].
    destruct (HF t Ht e He) as [del Hdel].
    exists del; split; [apply cond_pos |].
    intros _ y Hy.
    destruct (Req_dec y t) as [-> | Hyt].
    - replace (F t - F t - f t * (t - t)) with 0 by ring; rewrite Rabs_R0.
      apply Rmult_le_pos; [lra | apply Rabs_pos].
    - assert (Hh : y - t <> 0) by (intros E; apply Hyt; lra).
      pose proof (Hdel (y - t) Hh Hy) as H.
      replace (t + (y - t)) with y in H by ring.
      replace (F y - F t - f t * (y - t)) with (((F y - F t) / (y - t) - f t) * (y - t))
        by (field; exact Hh).
      rewrite Rabs_mult.
      apply Rmult_le_compat_r; [apply Rabs_pos | lra]. }
  destruct (gauge_select Q Hmono Hex) as [g Hg].
  exists g; split; [intros t; apply Hg |].
  assert (Hclaim : forall P u, tagged_partition u b P -> gauge_fine g u P -> a <= u ->
    Rabs (riemann_sum f u P - (F b - F u)) <= e * (b - u)).
  { induction P as [| [t x] P IH]; intros u HP HFg Hau; simpl in HP, HFg |- *.
    - subst u; replace (0 - (F b - F b)) with 0 by ring; rewrite Rabs_R0; right; ring.
    - destruct HP as [H1 [H2 H3]]; destruct HFg as [F1 [F2 F3]].
      pose proof (tagged_partition_le x b P H3) as Hxb.
      destruct (Hg t) as [Hgt HQt].
      assert (Ht : a <= t <= b) by lra.
      assert (Ex : Rabs (F x - F t - f t * (x - t)) <= e * Rabs (x - t)).
      { apply (HQt Ht); rewrite Rabs_pos_eq by lra; lra. }
      assert (Eu : Rabs (F u - F t - f t * (u - t)) <= e * Rabs (u - t)).
      { apply (HQt Ht); rewrite Rabs_left1 by lra; lra. }
      rewrite (Rabs_pos_eq (x - t)) in Ex by lra.
      rewrite (Rabs_left1 (u - t)) in Eu by lra.
      specialize (IH x H3 F3 ltac:(lra)).
      replace (f t * (x - u) + riemann_sum f x P - (F b - F u)) with
        (- (F x - F t - f t * (x - t)) + (F u - F t - f t * (u - t)) +
         (riemann_sum f x P - (F b - F x))) by ring.
      eapply Rle_trans; [apply Rabs_triang |].
      eapply Rle_trans; [apply Rplus_le_compat_r, Rabs_triang |].
      rewrite Rabs_Ropp; lra. }
  intros P HP HFg.
  eapply Rle_lt_trans; [exact (Hclaim P a HP HFg (Rle_refl a)) |].
  apply Rlt_le_trans with (e * (b - a + 1)); [apply Rmult_lt_compat_l; lra |].
  right; unfold e; field; lra.
Qed.

(* Continuous functions are integrable on compact intervals. *)
Lemma HKintegrable_continuous (f : R -> R) (a b : R) :
  a <= b -> (forall t, a <= t <= b -> continuity_pt f t) -> HKintegrable f a b.
Proof.
  intros Hab Hc.
  exists (primitive Hab (FTC_P1 Hab Hc) b - primitive Hab (FTC_P1 Hab Hc) a).
  apply HKint_FTC; [exact Hab |].
  intros t Ht; exact (RiemannInt_P28 Hab Hc Ht).
Qed.

(** ** Limits of sequences *)

Lemma Un_cv_ext_tail (u v : nat -> R) (L : R) (N : nat) :
  (forall n, (N <= n)%nat -> u n = v n) -> Un_cv v L -> Un_cv u L.
Proof.
  intros E H eps Heps.
  destruct (H eps Heps) as [M HM].
  exists (Nat.max N M); intros n Hn.
  rewrite E by lia.
  apply HM; lia.
Qed.

Lemma Un_cv_const (c : R) : Un_cv (fun _ => c) c.
Proof.
  intros eps Heps; exists 0%nat; intros n _.
  unfold R_dist; replace (c - c) with 0 by ring; rewrite Rabs_R0; exact Heps.
Qed.

Lemma Un_cv_scal (c : R) (u : nat -> R) (L : R) :
  Un_cv u L -> Un_cv (fun n => c * u n) (c * L).
Proof. intros H; exact (CV_mult (fun _ => c) u c L (Un_cv_const c) H). Qed.

Lemma Un_cv_inv_INR : Un_cv (fun n => / INR n) 0.
Proof.
  apply cv_infty_cv_0.
  intros M; destruct (INR_unbounded M) as [N HN].
  exists N; intros n Hn.
  apply Rlt_le_trans with (INR N); [exact HN | apply le_INR; exact Hn].
Qed.

Lemma continuity_pt_lim (g : R -> R) (s0 : R) :
  continuity_pt g s0 -> forall eps, 0 < eps ->
  exists delta, 0 < delta /\ forall s, Rabs (s - s0) < delta -> Rabs (g s - g s0) < eps.
Proof.
  intros Hc eps Heps.
  destruct (Hc eps Heps) as [delta [Hd H]].
  exists delta; split; [exact Hd |].
  intros s Hs.
  destruct (Req_dec s s0) as [-> | Hne].
  - unfold Rminus; rewrite Rplus_opp_r, Rabs_R0; exact Heps.
  - exact (H s (conj (conj I (not_eq_sym Hne)) Hs)).
Qed.

(* Limits at infinity through the substitution s = 1 / n. *)
Lemma Un_cv_continuous_inv (u : nat -> R) (phi : R -> R) (N : nat) :
  continuity_pt phi 0 -> (forall n, (N <= n)%nat -> u n = phi (/ INR n)) -> Un_cv u (phi 0).
Proof.
  intros Hc E.
  apply (Un_cv_ext_tail u (fun n => phi (/ INR n)) (phi 0) N E).
  exact (continuity_seq phi (fun n => / INR n) 0 Hc Un_cv_inv_INR).
Qed.

(** ** Differentiability and continuity rules *)

Lemma DifferentiableAt_const (c x : R) : DifferentiableAt (fun _ => c) x.
Proof. exists 0; apply HasDerivAt_const. Qed.

Lemma DifferentiableAt_id (x : R) : DifferentiableAt (fun y => y) x.
Proof. exists 1; apply HasDerivAt_id. Qed.

Lemma DifferentiableAt_add (f g : R -> R) (x : R) :
  DifferentiableAt f x -> DifferentiableAt g x -> DifferentiableAt (fun y => f y + g y) x.
Proof. intros [lf Hf] [lg Hg]; exists (lf + lg); exact (HasDerivAt_add f g lf lg x Hf Hg). Qed.

Lemma DifferentiableAt_sub (f g : R -> R) (x : R) :
  DifferentiableAt f x -> DifferentiableAt g x -> DifferentiableAt (fun y => f y - g y) x.
Proof. intros [lf Hf] [lg Hg]; exists (lf - lg); exact (HasDerivAt_sub f g lf lg x Hf Hg). Qed.

Lemma DifferentiableAt_neg (f : R -> R) (x : R) :
  DifferentiableAt f x -> DifferentiableAt (fun y => - f y) x.
Proof. intros [lf Hf]; exists (- lf); exact (HasDerivAt_neg f lf x Hf). Qed.

Lemma DifferentiableAt_mul (f g : R -> R) (x : R) :
  DifferentiableAt f x -> DifferentiableAt g x -> DifferentiableAt (fun y => f y * g y) x.
Proof.
  intros [lf Hf] [lg Hg]; exists (lf * g x + f x * lg); exact (HasDerivAt_mul f g lf lg x Hf Hg).
Qed.

Lemma DifferentiableAt_inv (f : R -> R) (x : R) :
  f x <> 0 -> DifferentiableAt f x -> DifferentiableAt (fun y => / f y) x.
Proof. intros Hx [lf Hf]; exists (- lf / f x ^ 2); exact (HasDerivAt_inv f lf x Hx Hf). Qed.

Lemma DifferentiableAt_div (f g : R -> R) (x : R) :
  g x <> 0 -> DifferentiableAt f x -> DifferentiableAt g x ->
  DifferentiableAt (fun y => f y / g y) x.
Proof.
  intros Hx [lf Hf] [lg Hg]; exists ((lf * g x - f x * lg) / g x ^ 2).
  exact (HasDerivAt_div f g lf lg x Hx Hf Hg).
Qed.

Lemma DifferentiableAt_pow (f : R -> R) (n : nat) (x : R) :
  DifferentiableAt f x -> DifferentiableAt (fun y => f y ^ n) x.
Proof.
  intros [lf Hf]; exists (INR n * f x ^ Init.Nat.pred n * lf); exact (HasDerivAt_pow f n lf x Hf).
Qed.

Lemma DifferentiableAt_atan_comp (f : R -> R) (x : R) :
  DifferentiableAt f x -> DifferentiableAt (fun y => atan (f y)) x.
Proof. intros [lf Hf]; exists (/ (1 + f x ^ 2) * lf); exact (HasDerivAt_atan f lf x Hf). Qed.

Lemma DifferentiableAt_ln_comp (f : R -> R) (x : R) :
  0 < f x -> DifferentiableAt f x -> DifferentiableAt (fun y => ln (f y)) x.
Proof.
  intros Hx [lf Hf]; exists (/ f x * lf).
  exact (HasDerivAt_comp f ln lf (/ f x) x Hf (derivable_pt_lim_ln (f x) Hx)).
Qed.

Lemma DifferentiableAt_continuity_pt (f : R -> R) (x : R) :
  DifferentiableAt f x -> continuity_pt f x.
Proof. intros [l Hl]; apply derivable_continuous_pt; exact (exist _ l Hl). Qed.

Lemma HasDerivAt_continuity_pt (f : R -> R) (l x : R) : HasDerivAt f l x -> continuity_pt f x.
Proof. intros H; apply DifferentiableAt_continuity_pt; exists l; exact H. Qed.

Lemma continuity_pt_Rabs_comp (k : R -> R) (t : R) :
  continuity_pt k t -> continuity_pt (fun x => Rabs (k x)) t.
Proof. intros H; exact (continuity_pt_comp k Rabs t H (Rcontinuity_abs (k t))). Qed.

(* Differentiability of explicit expressions; side conditions are left as goals. *)
Ltac diff_tac :=
  repeat first
    [ apply DifferentiableAt_const | apply DifferentiableAt_id
    | apply DifferentiableAt_div | apply DifferentiableAt_inv
    | apply DifferentiableAt_add | apply DifferentiableAt_sub | apply DifferentiableAt_neg
    | apply DifferentiableAt_mul | apply DifferentiableAt_pow
    | apply DifferentiableAt_atan_comp | apply DifferentiableAt_ln_comp ].

(** ** Evaluating integrals *)

Lemma integral_eq (f : R -> R) (L : R) :
  Integrable f -> Un_cv (fun n => HKval f (- INR n) (INR n)) L -> integral f = L.
Proof.
  intros Hf HL; unfold integral.
  destruct (pdec (Integrable f)) as [_ | N]; [| contradiction].
  apply R_iota_spec; [exact HL |].
  intros L' HL'; exact (UL_sequence _ L' L HL' HL).
Qed.

(* A nonnegative function with a bounded antiderivative G on R is integrable, with integral
   the limit of G n - G (-n). *)
Lemma integral_of_antiderivative (g G : R -> R) (C L : R) :
  (forall t, 0 <= g t) -> (forall t, HasDerivAt G (g t) t) -> (forall t, Rabs (G t) <= C) ->
  Un_cv (fun n => G (INR n) - G (- INR n)) L -> Integrable g /\ integral g = L.
Proof.
  intros Hg HG HC HL.
  assert (Hab : forall a b, a <= b -> HKint (fun x => Rabs (g x)) a b (G b - G a)).
  { intros a b Hab; apply HKint_ext with g; [intros t _; apply Rabs_pos_eq, Hg |].
    apply HKint_FTC; [exact Hab | intros t _; apply HG]. }
  assert (Hint : Integrable g).
  { split; [| split].
    - intros a b Hab'; exists (G b - G a); apply HKint_FTC; [exact Hab' | intros t _; apply HG].
    - intros a b Hab'; exists (G b - G a); apply Hab, Hab'.
    - exists (2 * C); intros a b I Hab' HI.
      rewrite (HKint_unique _ a b I (G b - G a) Hab' HI (Hab a b Hab')).
      pose proof (HC a) as Ha; pose proof (HC b) as Hb.
      pose proof (Rle_abs (G b)) as Hb'; pose proof (Rle_abs (- G a)) as Ha'.
      rewrite Rabs_Ropp in Ha'; lra. }
  split; [exact Hint |].
  apply integral_eq; [exact Hint |].
  apply (Un_cv_ext_tail _ (fun n => G (INR n) - G (- INR n)) L 0); [| exact HL].
  intros n _; pose proof (pos_INR n).
  apply HKval_eq; [lra |].
  apply HKint_FTC; [lra | intros t _; apply HG].
Qed.

Lemma Integrable_const_mul (c : R) (f : R -> R) :
  Integrable f -> Integrable (fun x => c * f x).
Proof.
  intros [H1 [H2 [M HM]]]; split; [| split].
  - intros a b Hab; destruct (H1 a b Hab) as [I HI]; exists (c * I); apply HKint_scal; exact HI.
  - intros a b Hab; destruct (H2 a b Hab) as [I HI]; exists (Rabs c * I).
    apply HKint_ext with (fun x => Rabs c * Rabs (f x)); [intros t _; apply Rabs_mult |].
    apply HKint_scal; exact HI.
  - exists (Rabs c * M); intros a b I Hab HI.
    destruct (H2 a b Hab) as [J HJ].
    assert (HJ' : HKint (fun x => Rabs (c * f x)) a b (Rabs c * J)).
    { apply HKint_ext with (fun x => Rabs c * Rabs (f x)); [intros t _; apply Rabs_mult |].
      apply HKint_scal; exact HJ. }
    rewrite (HKint_unique _ a b I (Rabs c * J) Hab HI HJ').
    apply Rmult_le_compat_l; [apply Rabs_pos | exact (HM a b J Hab HJ)].
Qed.

Lemma integral_const_mul (c : R) (f : R -> R) :
  Integrable f -> integral (fun x => c * f x) = c * integral f.
Proof.
  intros Hf.
  assert (Hcf : Integrable (fun x => c * f x)) by (apply Integrable_const_mul; exact Hf).
  assert (Hval : forall n, HKval (fun x => c * f x) (- INR n) (INR n) =
                           c * HKval f (- INR n) (INR n)).
  { intros n; assert (Hn : - INR n <= INR n) by (pose proof (pos_INR n); lra).
    apply HKval_eq; [exact Hn |].
    apply HKint_scal, HKval_spec; [exact Hn | apply (proj1 Hf); exact Hn]. }
  destruct (classic (exists L, Un_cv (fun n => HKval f (- INR n) (INR n)) L)) as [[L HL] | N].
  - rewrite (integral_eq f L Hf HL).
    apply integral_eq; [exact Hcf |].
    apply (Un_cv_ext_tail _ (fun n => c * HKval f (- INR n) (INR n)) (c * L) 0);
      [intros n _; apply Hval | apply Un_cv_scal; exact HL].
  - unfold integral.
    destruct (pdec (Integrable (fun x => c * f x))) as [_ | N1]; [| contradiction].
    destruct (pdec (Integrable f)) as [_ | N2]; [| contradiction].
    rewrite (R_iota_none (Un_cv (fun n => HKval f (- INR n) (INR n))));
      [| intros [L [HL _]]; apply N; exists L; exact HL].
    rewrite Rmult_0_r.
    destruct (Req_dec c 0) as [Hc0 | Hc].
    + assert (H0 : Un_cv (fun n => HKval (fun x => c * f x) (- INR n) (INR n)) 0).
      { apply (Un_cv_ext_tail _ (fun _ => 0) 0 0); [| apply Un_cv_const].
        intros n _; rewrite Hval, Hc0; ring. }
      apply R_iota_spec; [exact H0 |].
      intros L' HL'; exact (UL_sequence _ L' 0 HL' H0).
    + apply R_iota_none.
      intros [L [HL _]]; apply N; exists (/ c * L).
      apply (Un_cv_ext_tail _ (fun n => / c * HKval (fun x => c * f x) (- INR n) (INR n))
        (/ c * L) 0); [| apply Un_cv_scal; exact HL].
      intros n _; rewrite Hval; field; exact Hc.
Qed.

(** ** Integrals away from 0 *)

Lemma indicator_in (S : R -> Prop) (f : R -> R) (t : R) : S t -> indicator S f t = f t.
Proof. intros H; unfold indicator; destruct (pdec (S t)); [reflexivity | contradiction]. Qed.

Lemma indicator_out (S : R -> Prop) (f : R -> R) (t : R) : ~ S t -> indicator S f t = 0.
Proof. intros H; unfold indicator; destruct (pdec (S t)); [contradiction | reflexivity]. Qed.

Lemma Rabs_indicator (S : R -> Prop) (f : R -> R) (t : R) :
  Rabs (indicator S f t) = indicator S (fun s => Rabs (f s)) t.
Proof. unfold indicator; destruct (pdec (S t)); [reflexivity | apply Rabs_R0]. Qed.

Lemma HKintegrable_chasles (f : R -> R) (a b c : R) :
  a <= b -> b <= c -> HKintegrable f a b -> HKintegrable f b c -> HKintegrable f a c.
Proof.
  intros Hab Hbc [I HI] [J HJ]; exists (I + J); exact (HKint_chasles f a b c I J Hab Hbc HI HJ).
Qed.

Lemma HKint_cutoff_left (k : R -> R) (eps u v I : R) :
  0 < eps -> v <= - eps -> HKint k u v I ->
  HKint (indicator (fun t => eps < Rabs t) k) u v I.
Proof.
  intros He Hv H.
  apply (HKint_point _ k u v (- eps)); [| exact H].
  intros t [_ Ht] Htc; apply indicator_in.
  destruct (Rle_lt_or_eq_dec t (- eps) ltac:(lra)) as [Hlt | Heq]; [| contradiction].
  rewrite Rabs_left by lra; lra.
Qed.

Lemma HKint_cutoff_right (k : R -> R) (eps u v I : R) :
  0 < eps -> eps <= u -> HKint k u v I ->
  HKint (indicator (fun t => eps < Rabs t) k) u v I.
Proof.
  intros He Hu H.
  apply (HKint_point _ k u v eps); [| exact H].
  intros t [Ht _] Htc; apply indicator_in.
  destruct (Rle_lt_or_eq_dec eps t ltac:(lra)) as [Hlt | Heq];
    [| exfalso; apply Htc; symmetry; exact Heq].
  rewrite Rabs_pos_eq by lra; exact Hlt.
Qed.

Lemma HKint_cutoff_mid (k : R -> R) (eps u v : R) :
  - eps <= u -> v <= eps -> HKint (indicator (fun t => eps < Rabs t) k) u v 0.
Proof.
  intros Hu Hv.
  apply HKint_ext with (fun _ => 0); [| apply HKint_zero].
  intros t Ht; apply indicator_out; intros Hlt.
  assert (Rabs t <= eps) by (apply Rabs_le; lra).
  lra.
Qed.

(* A function continuous where |t| >= eps is integrable on compact intervals after cutting
   out (-eps, eps). *)
Lemma HKintegrable_cutoff (k : R -> R) (eps a b : R) :
  0 < eps -> a <= b -> (forall t, eps <= Rabs t -> continuity_pt k t) ->
  HKintegrable (indicator (fun t => eps < Rabs t) k) a b.
Proof.
  intros He Hab Hc.
  assert (HL : forall u v, u <= v -> v <= - eps ->
            HKintegrable (indicator (fun t => eps < Rabs t) k) u v).
  { intros u v Huv Hv.
    destruct (HKintegrable_continuous k u v Huv) as [I HI].
    - intros t Ht; apply Hc; rewrite Rabs_left by lra; lra.
    - exists I; apply HKint_cutoff_left; assumption. }
  assert (HM : forall u v, - eps <= u -> v <= eps ->
            HKintegrable (indicator (fun t => eps < Rabs t) k) u v).
  { intros u v Hu Hv; exists 0; apply HKint_cutoff_mid; assumption. }
  assert (HR : forall u v, u <= v -> eps <= u ->
            HKintegrable (indicator (fun t => eps < Rabs t) k) u v).
  { intros u v Huv Hu.
    destruct (HKintegrable_continuous k u v Huv) as [I HI].
    - intros t Ht; apply Hc; rewrite Rabs_pos_eq by lra; lra.
    - exists I; apply HKint_cutoff_right; assumption. }
  destruct (Rle_or_lt b (- eps)) as [Hb1 | Hb1]; [apply HL; assumption |].
  destruct (Rle_or_lt a (- eps)) as [Ha1 | Ha1].
  - apply HKintegrable_chasles with (- eps); [exact Ha1 | lra | apply HL; lra |].
    destruct (Rle_or_lt b eps) as [Hb2 | Hb2]; [apply HM; lra |].
    apply HKintegrable_chasles with eps; [lra | lra | apply HM; lra | apply HR; lra].
  - destruct (Rle_or_lt b eps) as [Hb2 | Hb2]; [apply HM; lra |].
    destruct (Rle_or_lt a eps) as [Ha2 | Ha2].
    + apply HKintegrable_chasles with eps; [exact Ha2 | lra | apply HM; lra | apply HR; lra].
    + apply HR; lra.
Qed.

(* The integral over [-n, n] minus (-eps, eps) through an antiderivative on |t| >= eps. *)
Lemma HKint_cutoff_sym (k G : R -> R) (eps n : R) :
  0 < eps -> eps <= n -> (forall t, eps <= Rabs t -> HasDerivAt G (k t) t) ->
  HKint (indicator (fun t => eps < Rabs t) k) (- n) n (G (- eps) - G (- n) + (G n - G eps)).
Proof.
  intros He Hn HG.
  apply HKint_eq_val with (G (- eps) - G (- n) + (0 + (G n - G eps))); [ring |].
  apply HKint_chasles with (- eps); [lra | lra | |].
  - apply HKint_cutoff_left; [exact He | lra |].
    apply HKint_FTC; [lra |].
    intros t Ht; apply HG; rewrite Rabs_left by lra; lra.
  - apply HKint_chasles with eps; [lra | lra | apply HKint_cutoff_mid; lra |].
    apply HKint_cutoff_right; [exact He | lra |].
    apply HKint_FTC; [lra |].
    intros t Ht; apply HG; rewrite Rabs_pos_eq by lra; lra.
Qed.

(* Integrability away from 0 from continuity and a dominating function with a bounded
   antiderivative. *)
Lemma IntegrableOn_cutoff (k D A : R -> R) (eps M : R) :
  0 < eps -> (forall t, eps <= Rabs t -> continuity_pt k t) ->
  (forall t, eps < Rabs t -> Rabs (k t) <= D t) -> (forall t, 0 <= D t) ->
  (forall t, HasDerivAt A (D t) t) -> (forall a b, a <= b -> A b - A a <= M) ->
  IntegrableOn k (fun t => eps < Rabs t).
Proof.
  intros He Hc Hk HD HA HM.
  unfold IntegrableOn, Integrable.
  set (S := fun t => eps < Rabs t).
  split; [| split].
  - intros a b Hab; apply HKintegrable_cutoff; assumption.
  - intros a b Hab.
    destruct (HKintegrable_cutoff (fun s => Rabs (k s)) eps a b He Hab) as [I HI].
    + intros t Ht; apply continuity_pt_Rabs_comp, Hc, Ht.
    + exists I; apply HKint_ext with (indicator S (fun s => Rabs (k s)));
        [intros t _; apply Rabs_indicator | exact HI].
  - exists M; intros a b I Hab HI.
    apply Rle_trans with (A b - A a); [| apply HM; exact Hab].
    apply (HKint_le (fun x => Rabs (indicator S k x)) D a b); [exact Hab | | exact HI |].
    + intros t _; cbv beta; rewrite Rabs_indicator; unfold indicator.
      destruct (pdec (S t)) as [Hs | _]; [apply Hk, Hs | apply HD].
    + apply HKint_FTC; [exact Hab | intros t _; apply HA].
Qed.

(* The integral away from (-eps, eps) through an antiderivative on |t| >= eps. *)
Lemma set_integral_cutoff (k G : R -> R) (eps L : R) :
  0 < eps -> (forall t, eps <= Rabs t -> HasDerivAt G (k t) t) ->
  IntegrableOn k (fun t => eps < Rabs t) ->
  Un_cv (fun n => G (INR n) - G (- INR n)) L ->
  set_integral (fun t => eps < Rabs t) k = L + (G (- eps) - G eps).
Proof.
  intros He HG HI HL.
  unfold set_integral; apply integral_eq; [exact HI |].
  destruct (INR_unbounded eps) as [N HN].
  apply (Un_cv_ext_tail _ (fun n => (G (INR n) - G (- INR n)) + (G (- eps) - G eps)) _ N).
  - intros n Hn.
    assert (Hn' : eps <= INR n) by (pose proof (le_INR N n Hn); lra).
    apply HKval_eq; [lra |].
    apply HKint_eq_val with (G (- eps) - G (- INR n) + (G (INR n) - G eps)); [ring |].
    apply HKint_cutoff_sym; assumption.
  - apply CV_plus; [exact HL | apply Un_cv_const].
Qed.

(* The principal value through an antiderivative G of f (x - t) / t on t <> 0: the limit
   L of G n - G (-n) and the vanishing of G (-s) - G s as s -> 0+ give the value L / pi. *)
Lemma HasHilbertPV_of_antiderivative (f G : R -> R) (x L : R) :
  (forall eps, 0 < eps -> IntegrableOn (fun t => f (x - t) / t) (fun t => eps < Rabs t)) ->
  (forall t, t <> 0 -> HasDerivAt G (f (x - t) / t) t) ->
  Un_cv (fun n => G (INR n) - G (- INR n)) L ->
  (forall eta, 0 < eta -> exists delta, 0 < delta /\
     forall s, 0 < s -> s < delta -> Rabs (G (- s) - G s) < eta) ->
  HasHilbertPV f x (L / PI).
Proof.
  intros HI HG HL Hpsi.
  unfold HasHilbertPV; split; [exact HI |].
  intros eta Heta.
  pose proof PI_RGT_0 as Hpi.
  destruct (Hpsi (eta * PI)) as [delta [Hd Hb]]; [apply Rmult_lt_0_compat; lra |].
  exists delta; split; [exact Hd |].
  intros eps He Hed.
  unfold hilbertTruncation.
  assert (E : set_integral (fun t => eps < Rabs t) (fun t => f (x - t) / t) =
              L + (G (- eps) - G eps)).
  { apply set_integral_cutoff; [exact He | | apply HI, He | exact HL].
    intros t Ht; apply HG; intros Ht0; rewrite Ht0, Rabs_R0 in Ht; lra. }
  rewrite E.
  replace (/ PI * (L + (G (- eps) - G eps)) - L / PI) with ((G (- eps) - G eps) / PI)
    by (field; lra).
  unfold Rdiv; rewrite Rabs_mult, (Rabs_pos_eq (/ PI))
    by (apply Rlt_le, Rinv_0_lt_compat; lra).
  apply Rmult_lt_reg_r with PI; [lra |].
  rewrite Rmult_assoc, Rinv_l by lra; rewrite Rmult_1_r.
  apply Hb; assumption.
Qed.

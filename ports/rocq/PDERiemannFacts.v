(** * Facts about Riemann integrals of real functions

    Products of bounded Riemann integrable functions (from [is_subdivision_binop] to
    [continuity_bounded]), changing a function at the endpoints of the interval or at one
    point, functions that agree with different integrable functions on the two sides of 0,
    and functions that vanish outside a bounded interval. *)

From Stdlib Require Import Reals Lra Lia RList.
From Coqtail.Reals Require Import Rintegral.

Local Open Scope R_scope.

(** * Products of Riemann integrable functions *)

(* A pointwise combination of two step functions adapted to a common subdivision is a step
   function adapted to it (as StepFun_P26 for f + l g). *)
Lemma is_subdivision_binop (op : R -> R -> R) (a b : R) (f g : R -> R) (l1 : list R) :
  is_subdivision f a b l1 -> is_subdivision g a b l1 ->
  is_subdivision (fun x => op (f x) (g x)) a b l1.
Proof.
  intros (x0, (H0, (H1, (H2, (H3, H4))))) (x, (_, (_, (_, (_, H9))))).
  exists (FF l1 (fun x => op (f x) (g x))); repeat split.
  1, 2, 3: assumption.
  - apply StepFun_P20; rewrite H3; auto with arith.
  - intros i H8 x1 H10; unfold open_interval in H10, H9, H4;
      rewrite (H9 _ H8 _ H10); rewrite (H4 _ H8 _ H10);
      assert (H11 : l1 <> nil).
    { red; intro H11; rewrite H11 in H8; elim (Nat.nlt_0_r _ H8). }
    destruct (RList_P19 _ H11) as (r, (r0, H12));
      rewrite H12; unfold FF;
      change (op (pos_Rl x0 i) (pos_Rl x i) =
        pos_Rl (List.map (fun x2 : R => op (f x2) (g x2)) (mid_Rlist (cons r r0) r)) (S i));
      rewrite RList_P12.
    + rewrite RList_P13.
      * rewrite <- H12. rewrite (H9 _ H8); [| cbv beta; lra].
        rewrite (H4 _ H8); [reflexivity | cbv beta; lra].
      * rewrite <- H12; assumption.
    + rewrite RList_P14; simpl; rewrite H12 in H8; simpl in H8;
        apply -> Nat.succ_lt_mono; apply H8.
Qed.

Lemma StepFun_binop (op : R -> R -> R) (a b : R) (f g : StepFun a b) :
  IsStepFun (fun x => op (f x) (g x)) a b.
Proof.
  destruct (pre f) as [lf Hf]. destruct (pre g) as [lg Hg].
  exists (cons_ORlist lf lg). apply is_subdivision_binop.
  - apply StepFun_P23 with g; assumption.
  - apply StepFun_P25 with f; assumption.
Qed.

(* Clipping to [-c, c] moves a value no farther from any point of [-c, c]. *)
Definition clip (c x : R) : R := Rmax (- c) (Rmin c x).

Lemma clip_bound (c x : R) : 0 <= c -> Rabs (clip c x) <= c.
Proof.
  intro Hc. unfold clip. apply Rabs_le. split; [apply Rmax_l |].
  apply Rmax_lub; [lra | apply Rmin_l].
Qed.

Lemma clip_dist (c x y : R) : Rabs y <= c -> Rabs (y - clip c x) <= Rabs (y - x).
Proof.
  intro Hy. pose proof (Rle_abs y). pose proof (Rle_abs (- y)) as Hy'. rewrite Rabs_Ropp in Hy'.
  unfold clip. destruct (Rle_dec c x) as [Hcx | Hcx].
  - rewrite Rmin_left by exact Hcx. rewrite Rmax_right by lra.
    rewrite (Rabs_left1 (y - c)) by lra. rewrite (Rabs_left1 (y - x)) by lra. lra.
  - rewrite Rmin_right by lra. destruct (Rle_dec (- c) x) as [Hcx' | Hcx'].
    + rewrite Rmax_right by exact Hcx'. lra.
    + rewrite Rmax_left by lra.
      rewrite (Rabs_pos_eq (y - - c)) by lra. rewrite (Rabs_pos_eq (y - x)) by lra. lra.
Qed.

(* Bounded Riemann integrable functions have a Riemann integrable product: if phi_i are step
   functions with |f_i - phi_i| <= psi_i, the clipped step functions c_i satisfy
   |f_1 f_2 - c_1 c_2| <= |f_1 - c_1| |f_2| + |c_1| |f_2 - c_2| <= B (psi_1 + psi_2). *)
Theorem Riemann_integrable_mult (f g : R -> R) (a b Bf Bg : R) :
  (forall t, Rmin a b <= t <= Rmax a b -> Rabs (f t) <= Bf) ->
  (forall t, Rmin a b <= t <= Rmax a b -> Rabs (g t) <= Bg) ->
  Riemann_integrable f a b -> Riemann_integrable g a b ->
  Riemann_integrable (fun t => f t * g t) a b.
Proof.
  intros Hf Hg pr1 pr2 eps.
  pose (B := Rabs Bf + Rabs Bg + 1).
  assert (HB : 0 < B) by (unfold B; pose proof (Rabs_pos Bf); pose proof (Rabs_pos Bg); lra).
  assert (Heta : 0 < eps / (2 * B)) by (apply Rdiv_lt_0_compat; [apply cond_pos | lra]).
  destruct (pr1 (mkposreal _ Heta)) as [phi1 [psi1 [H1 H1']]].
  destruct (pr2 (mkposreal _ Heta)) as [phi2 [psi2 [H2 H2']]].
  simpl in H1', H2'.
  pose (c1 := mkStepFun (StepFun_binop (fun u _ => clip (Rabs Bf) u) a b phi1 phi1)).
  pose (c2 := mkStepFun (StepFun_binop (fun u _ => clip (Rabs Bg) u) a b phi2 phi2)).
  exists (mkStepFun (StepFun_binop Rmult a b c1 c2)).
  exists (mkStepFun (StepFun_P28 B (mkStepFun (StepFun_P4 a b 0))
                       (mkStepFun (StepFun_P28 1 psi1 psi2)))).
  split.
  - intros t Ht.
    change (Rabs (f t * g t - clip (Rabs Bf) (phi1 t) * clip (Rabs Bg) (phi2 t)) <=
            0 + B * (psi1 t + 1 * psi2 t)).
    specialize (Hf t Ht). specialize (Hg t Ht). specialize (H1 t Ht). specialize (H2 t Ht).
    pose proof (Rle_abs Bf). pose proof (Rle_abs Bg).
    pose proof (Rabs_pos Bf). pose proof (Rabs_pos Bg).
    pose proof (clip_dist (Rabs Bf) (phi1 t) (f t) ltac:(lra)) as E1.
    pose proof (clip_dist (Rabs Bg) (phi2 t) (g t) ltac:(lra)) as E2.
    pose proof (clip_bound (Rabs Bf) (phi1 t) (Rabs_pos Bf)) as E3.
    pose proof (Rabs_pos (f t - phi1 t)). pose proof (Rabs_pos (g t - phi2 t)).
    replace (f t * g t - clip (Rabs Bf) (phi1 t) * clip (Rabs Bg) (phi2 t)) with
      ((f t - clip (Rabs Bf) (phi1 t)) * g t +
       clip (Rabs Bf) (phi1 t) * (g t - clip (Rabs Bg) (phi2 t))) by ring.
    eapply Rle_trans; [apply Rabs_triang |]. rewrite !Rabs_mult.
    assert (E4 : Rabs (f t - clip (Rabs Bf) (phi1 t)) * Rabs (g t) <= psi1 t * B).
    { apply Rmult_le_compat; [apply Rabs_pos | apply Rabs_pos | lra | unfold B; lra]. }
    assert (E5 : Rabs (clip (Rabs Bf) (phi1 t)) * Rabs (g t - clip (Rabs Bg) (phi2 t)) <=
                 B * psi2 t).
    { apply Rmult_le_compat; [apply Rabs_pos | apply Rabs_pos | unfold B; lra | lra]. }
    lra.
  - rewrite StepFun_P30, StepFun_P30, StepFun_P18.
    replace (0 * (b - a) + B * (RiemannInt_SF psi1 + 1 * RiemannInt_SF psi2)) with
      (B * RiemannInt_SF psi1 + B * RiemannInt_SF psi2) by ring.
    eapply Rle_lt_trans; [apply Rabs_triang |]. rewrite !Rabs_mult, (Rabs_pos_eq B) by lra.
    apply (Rlt_le_trans _ (B * (eps / (2 * B)) + B * (eps / (2 * B)))).
    + apply Rplus_lt_compat; apply Rmult_lt_compat_l; assumption.
    + right. field. lra.
Qed.

Lemma Riemann_integrable_plus (f g : R -> R) (a b : R) :
  Riemann_integrable f a b -> Riemann_integrable g a b ->
  Riemann_integrable (fun t => f t + g t) a b.
Proof.
  intros pr1 pr2. apply (Riemann_integrable_eq_compat (fun t => f t + 1 * g t)).
  - intros x _. ring.
  - exact (RiemannInt_P10 1 pr1 pr2).
Qed.

Lemma continuity_bounded (f : R -> R) (a b : R) :
  a <= b -> (forall t, a <= t <= b -> continuity_pt f t) ->
  exists M, forall t, a <= t <= b -> Rabs (f t) <= M.
Proof.
  intros Hab Hc.
  destruct (continuity_ab_maj (fun t => Rabs (f t)) a b Hab) as [m [Hm _]].
  - intros t Ht. apply (continuity_pt_comp f Rabs t (Hc t Ht)). apply Rcontinuity_abs.
  - exists (Rabs (f m)). exact Hm.
Qed.

(** * Changing a function at finitely many points *)

(* A function that vanishes inside [[a, b]] is a step function on [[a, b]]. *)
Lemma IsStepFun_endpoints (h : R -> R) (a b : R) :
  a <= b -> (forall x, a < x < b -> h x = 0) -> IsStepFun h a b.
Proof.
  intros Hab Hh. exists (cons a (cons b nil)). exists (cons 0 nil).
  unfold adapted_couple. rewrite Rmin_left, Rmax_right by exact Hab.
  repeat split.
  - intros i Hi. simpl in Hi. assert (i = 0)%nat by lia. subst i. simpl. exact Hab.
  - intros i Hi. simpl in Hi. assert (i = 0)%nat by lia. subst i.
    intros x Hx. unfold open_interval in Hx. simpl in Hx |- *. apply Hh. exact Hx.
Qed.

Lemma Riemann_integrable_endpoints (f g : R -> R) (a b : R) :
  a <= b -> (forall x, a < x < b -> g x = f x) ->
  Riemann_integrable f a b -> Riemann_integrable g a b.
Proof.
  intros Hab Heq pr.
  assert (Hs : IsStepFun (fun x => g x - f x) a b).
  { apply IsStepFun_endpoints; [exact Hab |]. intros x Hx. rewrite (Heq x Hx). ring. }
  assert (Hh : Riemann_integrable (fun x => g x - f x) a b).
  { intro eps. exists (mkStepFun Hs). exists (mkStepFun (StepFun_P4 a b 0)). split.
    - intros t _. change (Rabs ((g t - f t) - (g t - f t)) <= fct_cte 0 t).
      unfold fct_cte. replace ((g t - f t) - (g t - f t)) with 0 by ring.
      rewrite Rabs_R0. apply Rle_refl.
    - rewrite StepFun_P18, Rmult_0_l, Rabs_R0. apply cond_pos. }
  apply (Riemann_integrable_ext (f := fun x => f x + 1 * (g x - f x))).
  - intros x _. ring.
  - exact (RiemannInt_P10 1 pr Hh).
Qed.

Lemma Rint_endpoints (f g : R -> R) (a b I : R) :
  a <= b -> (forall x, a < x < b -> g x = f x) -> Rint f a b I -> Rint g a b I.
Proof.
  intros Hab Heq [pr Hpr].
  exists (Riemann_integrable_endpoints f g a b Hab Heq pr).
  rewrite <- Hpr. apply RiemannInt_P18; [exact Hab |]. exact Heq.
Qed.

Local Lemma Rint_point_le (f g : R -> R) (a b p I : R) :
  a <= b -> (forall x, x <> p -> g x = f x) -> Rint f a b I -> Rint g a b I.
Proof.
  intros Hab Heq HI.
  destruct (Rlt_dec a p) as [Hap | Hap]; [destruct (Rlt_dec p b) as [Hpb | Hpb] |].
  - destruct (Rint_subinterval f a p b I (conj (Rlt_le _ _ Hap) (Rlt_le _ _ Hpb)) HI)
      as [y H1 H2].
    apply (Rint_eq (y + (I - y)) I g a b); [| ring].
    apply (Rint_Chasles g a p b y (I - y)).
    + apply (Rint_endpoints f g a p y); [lra | intros x Hx; apply Heq; lra | exact H1].
    + apply (Rint_endpoints f g p b (I - y)); [lra | intros x Hx; apply Heq; lra | exact H2].
  - apply (Rint_endpoints f g a b I Hab); [intros x Hx; apply Heq; lra | exact HI].
  - apply (Rint_endpoints f g a b I Hab); [intros x Hx; apply Heq; lra | exact HI].
Qed.

(* Changing a function at one point changes neither its integrability nor its integral. *)
Lemma Rint_point (f g : R -> R) (a b p I : R) :
  (forall x, x <> p -> g x = f x) -> Rint f a b I -> Rint g a b I.
Proof.
  intros Heq HI. destruct (Rle_dec a b) as [Hab | Hab].
  - exact (Rint_point_le f g a b p I Hab Heq HI).
  - apply Rint_reverse_1. apply (Rint_point_le f g b a p (- I)); [lra | exact Heq |].
    apply Rint_reverse_2. exact HI.
Qed.

Local Lemma Riemann_integrable_split0_le (f g h : R -> R) (a b : R) :
  a <= b -> (forall x, x < 0 -> h x = f x) -> (forall x, 0 < x -> h x = g x) ->
  Riemann_integrable f a b -> Riemann_integrable g a b -> Riemann_integrable h a b.
Proof.
  intros Hab Hf Hg prf prg.
  destruct (Rle_dec b 0) as [Hb | Hb].
  - apply (Riemann_integrable_endpoints f h a b Hab); [intros x Hx; apply Hf; lra | exact prf].
  - destruct (Rle_dec 0 a) as [Ha | Ha].
    + apply (Riemann_integrable_endpoints g h a b Hab); [intros x Hx; apply Hg; lra | exact prg].
    + apply (@RiemannInt_P24 h a 0 b).
      * apply (Riemann_integrable_endpoints f h a 0); [lra | intros x Hx; apply Hf; lra |].
        apply (RiemannInt_P22 prf). lra.
      * apply (Riemann_integrable_endpoints g h 0 b); [lra | intros x Hx; apply Hg; lra |].
        apply (RiemannInt_P23 prg). lra.
Qed.

(* A function equal to [f] on the negative and to [g] on the positive half-line. *)
Lemma Riemann_integrable_split0 (f g h : R -> R) (a b : R) :
  (forall x, x < 0 -> h x = f x) -> (forall x, 0 < x -> h x = g x) ->
  Riemann_integrable f a b -> Riemann_integrable g a b -> Riemann_integrable h a b.
Proof.
  intros Hf Hg prf prg. destruct (Rle_dec a b) as [Hab | Hab].
  - exact (Riemann_integrable_split0_le f g h a b Hab Hf Hg prf prg).
  - apply RiemannInt_P1. apply (Riemann_integrable_split0_le f g h b a); [lra | exact Hf | exact Hg | |].
    + exact (RiemannInt_P1 prf).
    + exact (RiemannInt_P1 prg).
Qed.

(** * Functions that vanish outside a bounded interval *)

(* Integrable on [[-B, B]] and zero outside: integrable on every interval. *)
Lemma Riemann_integrable_support (f : R -> R) (B a b : R) :
  (forall x, B < Rabs x -> f x = 0) -> Riemann_integrable f (- B) B ->
  Riemann_integrable f a b.
Proof.
  intros Hz pr.
  destruct (Rlt_dec B 0) as [HB | HB].
  { destruct (Rle_dec a b) as [Hab | Hab].
    - apply (Riemann_integrable_endpoints (fct_cte 0) f a b Hab); [| apply RiemannInt_P14].
      intros x _. unfold fct_cte. apply Hz. pose proof (Rabs_pos x). lra.
    - apply RiemannInt_P1.
      apply (Riemann_integrable_endpoints (fct_cte 0) f b a); [lra | | apply RiemannInt_P14].
      intros x _. unfold fct_cte. apply Hz. pose proof (Rabs_pos x). lra. }
  set (T := Rmax B (Rmax (Rabs a) (Rabs b))).
  assert (HTB : B <= T) by apply Rmax_l.
  assert (HTa : Rabs a <= T) by (eapply Rle_trans; [apply Rmax_l | apply Rmax_r]).
  assert (HTb : Rabs b <= T) by (eapply Rle_trans; [apply Rmax_r | apply Rmax_r]).
  pose proof (Rle_abs a) as Ha1. pose proof (Rle_abs (- a)) as Ha2. rewrite Rabs_Ropp in Ha2.
  pose proof (Rle_abs b) as Hb1. pose proof (Rle_abs (- b)) as Hb2. rewrite Rabs_Ropp in Hb2.
  assert (HT : Riemann_integrable f (- T) T).
  { apply (@RiemannInt_P24 f (- T) (- B) T).
    - apply (Riemann_integrable_endpoints (fct_cte 0) f (- T) (- B)); [lra | | apply RiemannInt_P14].
      intros x Hx. unfold fct_cte. apply Hz. rewrite Rabs_left by lra. lra.
    - apply (@RiemannInt_P24 f (- B) B T); [exact pr |].
      apply (Riemann_integrable_endpoints (fct_cte 0) f B T); [lra | | apply RiemannInt_P14].
      intros x Hx. unfold fct_cte. apply Hz. rewrite Rabs_right by lra. lra. }
  destruct (Rle_dec a b) as [Hab | Hab].
  - assert (H1 : Riemann_integrable f (- T) b) by (apply (RiemannInt_P22 HT); lra).
    apply (RiemannInt_P23 H1). lra.
  - apply RiemannInt_P1.
    assert (H1 : Riemann_integrable f (- T) a) by (apply (RiemannInt_P22 HT); lra).
    apply (RiemannInt_P23 H1). lra.
Qed.

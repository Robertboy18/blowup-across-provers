(** * Integrals of complex-valued functions of a real variable

    The definite-description part is in PDEBase. [CRint f a b I] says that both
    components of [f] are Riemann integrable on [[a, b]] with the components of [I] as
    integrals. *)

From Stdlib Require Import Reals Lra Lia Classical.
From Coqtail.Complex Require Import Complex Csequence Csequence_facts.
From Coqtail.Reals Require Import Rintegral.
From Coqtail.Complex Require Canalysis_def Canalysis_deriv.
From PDEPort Require Import PDEBase.

Local Abbreviation C := Cdefinitions.C.
Local Open Scope R_scope.
(** * Complex-valued functions of a real variable *)

Definition RC_continuous_at (f : R -> C) (t : R) : Prop :=
  forall eps, 0 < eps -> exists delta, 0 < delta /\
    forall u, Rabs (u - t) < delta -> Cnorm (f u - f t)%C < eps.

(* Derivative of a complex-valued function of a real variable, as a two-sided limit. *)
Definition RC_derivable_pt_lim (F : R -> C) (t : R) (l : C) : Prop :=
  forall eps, 0 < eps -> exists delta, 0 < delta /\
    forall h, h <> 0 -> Rabs h < delta -> Cnorm (Cscal (/ h) (F (t + h)%R - F t) - l)%C < eps.

Lemma Cnorm_Cre_minus_le (z w : C) : Rabs (Cre z - Cre w) <= Cnorm (z - w)%C.
Proof. rewrite Cre_minus_compat. apply Cre_le_Cnorm. Qed.

Lemma Cnorm_Cim_minus_le (z w : C) : Rabs (Cim z - Cim w) <= Cnorm (z - w)%C.
Proof. rewrite Cim_minus_compat. apply Cim_le_Cnorm. Qed.

Lemma RC_continuous_at_Cre (f : R -> C) (t : R) :
  RC_continuous_at f t -> continuity_pt (fun u => Cre (f u)) t.
Proof.
  intros Hf eps Heps. destruct (Hf eps Heps) as [d [Hd Hu]].
  exists d. split; [lra |]. intros u [_ Hut]. simpl in *. unfold R_dist in *.
  eapply Rle_lt_trans; [apply Cnorm_Cre_minus_le | apply Hu; exact Hut].
Qed.

Lemma RC_continuous_at_Cim (f : R -> C) (t : R) :
  RC_continuous_at f t -> continuity_pt (fun u => Cim (f u)) t.
Proof.
  intros Hf eps Heps. destruct (Hf eps Heps) as [d [Hd Hu]].
  exists d. split; [lra |]. intros u [_ Hut]. simpl in *. unfold R_dist in *.
  eapply Rle_lt_trans; [apply Cnorm_Cim_minus_le | apply Hu; exact Hut].
Qed.

(* Continuity of the two components gives continuity in norm. *)
Lemma RC_continuous_at_of_re_im (f : R -> C) (t : R) :
  continuity_pt (fun u => Cre (f u)) t -> continuity_pt (fun u => Cim (f u)) t ->
  RC_continuous_at f t.
Proof.
  intros Hre Him eps Heps.
  destruct (Hre (eps / 2) ltac:(lra)) as [d1 [Hd1 H1]].
  destruct (Him (eps / 2) ltac:(lra)) as [d2 [Hd2 H2]].
  exists (Rmin d1 d2). split; [apply Rmin_pos; lra |].
  intros u Hu. destruct (Req_dec u t) as [-> | Hne].
  - unfold Cminus. rewrite Cadd_opp_r, Cnorm_C0. exact Heps.
  - assert (Hu1 : Rabs (u - t) < d1) by (eapply Rlt_le_trans; [exact Hu | apply Rmin_l]).
    assert (Hu2 : Rabs (u - t) < d2) by (eapply Rlt_le_trans; [exact Hu | apply Rmin_r]).
    specialize (H1 u (conj (conj I (not_eq_sym Hne)) Hu1)).
    specialize (H2 u (conj (conj I (not_eq_sym Hne)) Hu2)).
    simpl in H1, H2. unfold R_dist in H1, H2.
    eapply Rle_lt_trans; [apply Cnorm_le_Cre_Cim |].
    rewrite <- Cre_minus_compat, <- Cim_minus_compat. lra.
Qed.

Lemma RC_derivable_Cre (F : R -> C) (t : R) (l : C) :
  RC_derivable_pt_lim F t l -> derivable_pt_lim (fun u => Cre (F u)) t (Cre l).
Proof.
  intros HF eps Heps. destruct (HF eps Heps) as [d [Hd Hh]].
  exists (mkposreal d Hd). intros h Hh0 Hhd. simpl in Hhd.
  eapply Rle_lt_trans; [| apply (Hh h Hh0 Hhd)].
  eapply Rle_trans; [| apply Cre_le_Cnorm]. right. f_equal. simpl. unfold Rdiv. ring.
Qed.

Lemma RC_derivable_Cim (F : R -> C) (t : R) (l : C) :
  RC_derivable_pt_lim F t l -> derivable_pt_lim (fun u => Cim (F u)) t (Cim l).
Proof.
  intros HF eps Heps. destruct (HF eps Heps) as [d [Hd Hh]].
  exists (mkposreal d Hd). intros h Hh0 Hhd. simpl in Hhd.
  eapply Rle_lt_trans; [| apply (Hh h Hh0 Hhd)].
  eapply Rle_trans; [| apply Cim_le_Cnorm]. right. f_equal. simpl. unfold Rdiv. ring.
Qed.

(** * Complex integrals over real intervals *)

(* [I] is the integral of [f] from [a] to [b]: both components are Riemann integrals. *)
Definition CRint (f : R -> C) (a b : R) (I : C) : Prop :=
  inhabited (Rint (fun t => Cre (f t)) a b (Cre I)) /\
  inhabited (Rint (fun t => Cim (f t)) a b (Cim I)).

Lemma CRint_unique (f : R -> C) (a b : R) (I J : C) :
  CRint f a b I -> CRint f a b J -> I = J.
Proof.
  intros [[H1] [H2]] [[H3] [H4]]. apply Ceq. split; eapply Rint_uniqueness; eassumption.
Qed.

(* The integral as a total function: its value is meaningful when the integral exists. *)
Definition CInt (f : R -> C) (a b : R) : C := C_iota (CRint f a b).

Lemma CInt_spec (f : R -> C) (a b : R) (I : C) : CRint f a b I -> CInt f a b = I.
Proof.
  intro HI. apply C_iota_spec; [exact HI |]. intros J HJ. exact (CRint_unique f a b J I HJ HI).
Qed.

Lemma CRint_CInt (f : R -> C) (a b : R) (I : C) : CRint f a b I -> CRint f a b (CInt f a b).
Proof. intro HI. rewrite (CInt_spec f a b I HI). exact HI. Qed.

Theorem CRint_continuity (f : R -> C) (a b : R) :
  a <= b -> (forall t, a <= t <= b -> RC_continuous_at f t) -> CRint f a b (CInt f a b).
Proof.
  intros Hab Hc.
  destruct (Rint_continuity (fun t => Cre (f t)) a b Hab
    (fun t Ht => RC_continuous_at_Cre f t (Hc t Ht))) as [x Hx].
  destruct (Rint_continuity (fun t => Cim (f t)) a b Hab
    (fun t Ht => RC_continuous_at_Cim f t (Hc t Ht))) as [y Hy].
  apply CRint_CInt with (x, y). split; constructor; assumption.
Qed.

(* Transport of an integral along pointwise equality of integrands and of values. *)
Local Lemma Rint_transport (f g : R -> R) (a b x y : R) :
  (forall t, Rmin a b <= t <= Rmax a b -> g t = f t) -> y = x ->
  Rint f a b x -> inhabited (Rint g a b y).
Proof. intros Hfg -> Hf. constructor. exact (Rint_eq_compat f g a b x Hfg Hf). Qed.

Lemma CRint_ext (f g : R -> C) (a b : R) (I : C) :
  (forall t, Rmin a b <= t <= Rmax a b -> g t = f t) -> CRint f a b I -> CRint g a b I.
Proof.
  intros Hfg [[H1] [H2]]. split.
  - apply (Rint_transport (fun t => Cre (f t)) _ a b (Cre I));
      [intros t Ht; now rewrite Hfg | reflexivity | exact H1].
  - apply (Rint_transport (fun t => Cim (f t)) _ a b (Cim I));
      [intros t Ht; now rewrite Hfg | reflexivity | exact H2].
Qed.

Lemma CRint_plus (f g : R -> C) (a b : R) (I J : C) :
  CRint f a b I -> CRint g a b J -> CRint (fun t => f t + g t)%C a b (I + J)%C.
Proof.
  intros [[H1] [H2]] [[H3] [H4]]. split; constructor.
  - exact (Rint_plus _ _ a b _ _ H1 H3).
  - exact (Rint_plus _ _ a b _ _ H2 H4).
Qed.

Lemma CRint_opp (f : R -> C) (a b : R) (I : C) :
  CRint f a b I -> CRint (fun t => - f t)%C a b (- I)%C.
Proof.
  intros [[H1] [H2]]. split; constructor.
  - exact (Rint_opp1 _ a b _ H1).
  - exact (Rint_opp1 _ a b _ H2).
Qed.

Lemma CRint_minus (f g : R -> C) (a b : R) (I J : C) :
  CRint f a b I -> CRint g a b J -> CRint (fun t => f t - g t)%C a b (I - J)%C.
Proof. intros Hf Hg. exact (CRint_plus f _ a b I _ Hf (CRint_opp g a b J Hg)). Qed.

Lemma CRint_mult_l (c : C) (f : R -> C) (a b : R) (I : C) :
  CRint f a b I -> CRint (fun t => c * f t)%C a b (c * I)%C.
Proof.
  intros [[H1] [H2]]. split; constructor.
  - exact (Rint_minus _ _ a b _ _ (Rint_scalar_mult_compat_l _ a b _ (Cre c) H1)
      (Rint_scalar_mult_compat_l _ a b _ (Cim c) H2)).
  - exact (Rint_plus _ _ a b _ _ (Rint_scalar_mult_compat_l _ a b _ (Cre c) H2)
      (Rint_scalar_mult_compat_l _ a b _ (Cim c) H1)).
Qed.

Lemma CRint_mult_r (c : C) (f : R -> C) (a b : R) (I : C) :
  CRint f a b I -> CRint (fun t => f t * c)%C a b (I * c)%C.
Proof.
  intro HI. rewrite Cmult_comm.
  apply CRint_ext with (fun t => c * f t)%C; [intros; apply Cmult_comm |].
  exact (CRint_mult_l c f a b I HI).
Qed.

Lemma CRint_scal (lambda : R) (f : R -> C) (a b : R) (I : C) :
  CRint f a b I -> CRint (fun t => Cscal lambda (f t)) a b (Cscal lambda I).
Proof.
  intros [[H1] [H2]]. split; constructor.
  - exact (Rint_scalar_mult_compat_l _ a b _ lambda H1).
  - exact (Rint_scalar_mult_compat_l _ a b _ lambda H2).
Qed.

Lemma CRint_Chasles (f : R -> C) (a b c : R) (I J : C) :
  CRint f a b I -> CRint f b c J -> CRint f a c (I + J)%C.
Proof.
  intros [[H1] [H2]] [[H3] [H4]]. split; constructor.
  - exact (Rint_Chasles _ a b c _ _ H1 H3).
  - exact (Rint_Chasles _ a b c _ _ H2 H4).
Qed.

Lemma CRint_reverse (f : R -> C) (a b : R) (I : C) :
  CRint f a b I -> CRint f b a (- I)%C.
Proof.
  intros [[H1] [H2]]. split; constructor.
  - exact (Rint_reverse_2 _ a b _ H1).
  - exact (Rint_reverse_2 _ a b _ H2).
Qed.

Lemma CRint_singleton (f : R -> C) (a : R) : CRint f a a Cdefinitions.C0.
Proof. split; constructor; apply Rint_singleton. Qed.

Lemma CRint_const (c : C) (a b : R) : CRint (fun _ => c) a b (Cscal (b - a) c).
Proof.
  split; constructor.
  - apply (Rint_eq _ _ _ a b (Rint_constant (Cre c) a b)). simpl. ring.
  - apply (Rint_eq _ _ _ a b (Rint_constant (Cim c) a b)). simpl. ring.
Qed.

Lemma CRint_sum (fn : nat -> R -> C) (In : nat -> C) (a b : R) (N : nat) :
  (forall n, (n <= N)%nat -> CRint (fn n) a b (In n)) ->
  CRint (fun t => sum_f_C0 (fun n => fn n t) N) a b (sum_f_C0 In N).
Proof.
  induction N as [| N IH]; intro Hn.
  - simpl. apply Hn. lia.
  - simpl. apply CRint_plus; [apply IH; intros n Hle; apply Hn; lia | apply Hn; lia].
Qed.

(** * The norm bound and the fundamental theorem of calculus *)

Local Lemma Cnorm_sq (z : C) : Cnorm z * Cnorm z = Cnorm_sqr z.
Proof.
  unfold Cnorm. apply sqrt_sqrt. unfold Cnorm_sqr.
  pose proof (pow2_ge_0 (Cre z)). pose proof (pow2_ge_0 (Cim z)). nra.
Qed.

Local Lemma Cre_conj_mult_le (z w : C) : Cre (Cconj z * w)%C <= Cnorm z * Cnorm w.
Proof.
  rewrite <- Cnorm_conj_compat with z, <- Cnorm_Cmult.
  eapply Rle_trans; [apply Rle_abs | apply Cre_le_Cnorm].
Qed.

Theorem CRint_norm_le (f : R -> C) (a b M : R) (I : C) :
  a <= b -> CRint f a b I -> (forall t, a <= t <= b -> Cnorm (f t) <= M) ->
  Cnorm I <= M * (b - a).
Proof.
  intros Hab HI HM.
  assert (HM0 : 0 <= M * (b - a)).
  { destruct (Req_dec a b) as [-> | Hne]; [rewrite Rminus_diag, Rmult_0_r; apply Rle_refl |].
    apply Rmult_le_pos; [| lra]. eapply Rle_trans; [apply Cnorm_pos | apply (HM a)]. lra. }
  destruct (Req_dec (Cnorm I) 0) as [H0 | Hne]; [rewrite H0; exact HM0 |].
  pose proof (Cnorm_pos I) as Hpos.
  destruct (CRint_mult_l (Cconj I) f a b I HI) as [[Hre] _].
  assert (Hle : Cre (Cconj I * I)%C <= Cnorm I * M * (b - a)).
  { apply (Rint_le_compat (fun t => Cre (Cconj I * f t)%C) (fct_cte (Cnorm I * M)) a b);
      [exact Hab | | exact Hre |].
    - intros u Hu. unfold fct_cte. eapply Rle_trans; [apply Cre_conj_mult_le |].
      apply Rmult_le_compat_l; [apply Cnorm_pos | apply HM; lra].
    - apply (Rint_eq _ _ _ a b (Rint_constant (Cnorm I * M) a b)). ring. }
  assert (Hsq : Cre (Cconj I * I)%C = Cnorm I * Cnorm I).
  { rewrite Cnorm_sq. unfold Cnorm_sqr. simpl. ring. }
  rewrite Hsq in Hle.
  apply (Rmult_le_reg_l (Cnorm I)); [lra |]. lra.
Qed.

(* Fundamental theorem of calculus for complex-valued functions of a real variable. *)
Theorem CRint_derive (F f : R -> C) (a b : R) :
  a <= b ->
  (forall t, a <= t <= b -> RC_derivable_pt_lim F t (f t)) ->
  (forall t, a <= t <= b -> RC_continuous_at f t) ->
  CRint f a b (F b - F a)%C.
Proof.
  intros Hab Hd Hc. split; constructor.
  - rewrite <- Cre_minus_compat.
    apply (Rint_derive (fun u => Cre (F u)) a b (fun u => Cre (f u)) Hab).
    + intros t Ht. apply RC_derivable_Cre. exact (Hd t Ht).
    + intros t Ht. apply RC_continuous_at_Cre. exact (Hc t Ht).
  - rewrite <- Cim_minus_compat.
    apply (Rint_derive (fun u => Cim (F u)) a b (fun u => Cim (f u)) Hab).
    + intros t Ht. apply RC_derivable_Cim. exact (Hd t Ht).
    + intros t Ht. apply RC_continuous_at_Cim. exact (Hc t Ht).
Qed.

(* Integrals of uniformly convergent sequences converge to the integral of the limit. *)
Theorem CRint_uniform_limit (fn : nat -> R -> C) (f : R -> C) (In : nat -> C) (I : C)
    (a b : R) :
  a <= b -> (forall n, CRint (fn n) a b (In n)) -> CRint f a b I ->
  (forall eps, 0 < eps -> exists N, forall n t, (N <= n)%nat -> a <= t <= b ->
     Cnorm (fn n t - f t)%C <= eps) ->
  Cseq_cv In I.
Proof.
  intros Hab Hn HI Hu eps Heps.
  destruct (Hu (eps / (b - a + 1))) as [N HN].
  { apply Rdiv_lt_0_compat; lra. }
  exists N. intros n Hn'.
  assert (Hb := CRint_norm_le (fun t => fn n t - f t)%C a b (eps / (b - a + 1)) (In n - I)%C
    Hab (CRint_minus _ _ a b _ _ (Hn n) HI) (fun t Ht => HN n t Hn' Ht)).
  eapply Rle_lt_trans; [exact Hb |].
  assert (H1 : eps / (b - a + 1) * (b - a) < eps / (b - a + 1) * (b - a + 1)).
  { apply Rmult_lt_compat_l; [apply Rdiv_lt_0_compat |]; lra. }
  replace (eps / (b - a + 1) * (b - a + 1)) with eps in H1 by (field; lra). exact H1.
Qed.

(** * Calculus rules for complex-valued functions of a real variable *)

Lemma Cscal_IRC (lambda : R) (z : C) : Cscal lambda z = (IRC lambda * z)%C.
Proof. destruct z as [x y]. unfold Cscal, Cmult, IRC, R_R_to_C. simpl. f_equal; ring. Qed.

Lemma C_continuity_pt_eps (g : C -> C) (z : C) :
  Canalysis_def.continuity_pt g z -> forall eps, 0 < eps -> exists delta, 0 < delta /\
    forall w, Cnorm (w - z)%C < delta -> Cnorm (g w - g z)%C < eps.
Proof.
  intros Hg eps Heps. destruct (Hg eps Heps) as [d [Hd Hw]]. exists d. split; [lra |].
  intros w Hwz. destruct (Ceq_dec w z) as [-> | Hne].
  - unfold Cminus. rewrite Cadd_opp_r, Cnorm_C0. exact Heps.
  - apply Hw. split; [split; [exact I | congruence] | exact Hwz].
Qed.

Lemma RC_continuous_at_comp (g : C -> C) (gamma : R -> C) (t : R) :
  RC_continuous_at gamma t -> Canalysis_def.continuity_pt g (gamma t) ->
  RC_continuous_at (fun u => g (gamma u)) t.
Proof.
  intros Hgamma Hg eps Heps.
  destruct (C_continuity_pt_eps g (gamma t) Hg eps Heps) as [d [Hd Hw]].
  destruct (Hgamma d Hd) as [d' [Hd' Hu]].
  exists d'. split; [exact Hd' |]. intros u Hut. apply Hw. apply Hu. exact Hut.
Qed.

Lemma RC_continuous_at_const (c : C) (t : R) : RC_continuous_at (fun _ => c) t.
Proof.
  intros eps Heps. exists 1. split; [lra |]. intros u _.
  unfold Cminus. rewrite Cadd_opp_r, Cnorm_C0. exact Heps.
Qed.

Lemma RC_continuous_at_plus (f g : R -> C) (t : R) :
  RC_continuous_at f t -> RC_continuous_at g t -> RC_continuous_at (fun u => f u + g u)%C t.
Proof.
  intros Hf Hg. apply RC_continuous_at_of_re_im.
  - exact (continuity_pt_plus _ _ t (RC_continuous_at_Cre f t Hf) (RC_continuous_at_Cre g t Hg)).
  - exact (continuity_pt_plus _ _ t (RC_continuous_at_Cim f t Hf) (RC_continuous_at_Cim g t Hg)).
Qed.

Lemma RC_continuous_at_mult (f g : R -> C) (t : R) :
  RC_continuous_at f t -> RC_continuous_at g t -> RC_continuous_at (fun u => f u * g u)%C t.
Proof.
  intros Hf Hg.
  pose proof (RC_continuous_at_Cre f t Hf) as H1. pose proof (RC_continuous_at_Cim f t Hf) as H2.
  pose proof (RC_continuous_at_Cre g t Hg) as H3. pose proof (RC_continuous_at_Cim g t Hg) as H4.
  apply RC_continuous_at_of_re_im.
  - exact (continuity_pt_minus _ _ t (continuity_pt_mult _ _ t H1 H3)
      (continuity_pt_mult _ _ t H2 H4)).
  - exact (continuity_pt_plus _ _ t (continuity_pt_mult _ _ t H1 H4)
      (continuity_pt_mult _ _ t H2 H3)).
Qed.

Lemma RC_continuous_at_scal (lambda : R -> R) (f : R -> C) (t : R) :
  continuity_pt lambda t -> RC_continuous_at f t ->
  RC_continuous_at (fun u => Cscal (lambda u) (f u)) t.
Proof.
  intros Hl Hf. apply RC_continuous_at_of_re_im.
  - exact (continuity_pt_mult _ _ t Hl (RC_continuous_at_Cre f t Hf)).
  - exact (continuity_pt_mult _ _ t Hl (RC_continuous_at_Cim f t Hf)).
Qed.

(* Derivatives can be computed on the real and imaginary parts. *)
Lemma RC_derivable_of_re_im (F : R -> C) (t : R) (l : C) :
  derivable_pt_lim (fun u => Cre (F u)) t (Cre l) ->
  derivable_pt_lim (fun u => Cim (F u)) t (Cim l) ->
  RC_derivable_pt_lim F t l.
Proof.
  intros Hre Him eps Heps.
  destruct (Hre (eps / 2) ltac:(lra)) as [d1 H1].
  destruct (Him (eps / 2) ltac:(lra)) as [d2 H2].
  exists (Rmin d1 d2). split; [apply Rmin_pos; apply cond_pos |].
  intros h Hh Hhd.
  specialize (H1 h Hh (Rlt_le_trans _ _ _ Hhd (Rmin_l _ _))).
  specialize (H2 h Hh (Rlt_le_trans _ _ _ Hhd (Rmin_r _ _))).
  eapply Rle_lt_trans; [apply Cnorm_le_Cre_Cim |].
  replace (Cre (Cscal (/ h) (F (t + h)%R - F t) - l)%C)
    with ((Cre (F (t + h)) - Cre (F t)) / h - Cre l) by (simpl; unfold Rdiv; ring).
  replace (Cim (Cscal (/ h) (F (t + h)%R - F t) - l)%C)
    with ((Cim (F (t + h)) - Cim (F t)) / h - Cim l) by (simpl; unfold Rdiv; ring).
  lra.
Qed.

Lemma RC_continuous_at_of_derivable (F : R -> C) (t : R) (l : C) :
  RC_derivable_pt_lim F t l -> RC_continuous_at F t.
Proof.
  intro HF. apply RC_continuous_at_of_re_im.
  - apply derivable_continuous_pt. exists (Cre l). exact (RC_derivable_Cre F t l HF).
  - apply derivable_continuous_pt. exists (Cim l). exact (RC_derivable_Cim F t l HF).
Qed.

Lemma RC_derivable_const (c : C) (t : R) : RC_derivable_pt_lim (fun _ => c) t Cdefinitions.C0.
Proof.
  apply RC_derivable_of_re_im; simpl; apply derivable_pt_lim_const.
Qed.

Lemma RC_derivable_plus (F G : R -> C) (t : R) (l m : C) :
  RC_derivable_pt_lim F t l -> RC_derivable_pt_lim G t m ->
  RC_derivable_pt_lim (fun u => F u + G u)%C t (l + m)%C.
Proof.
  intros HF HG. apply RC_derivable_of_re_im.
  - exact (derivable_pt_lim_plus _ _ t _ _ (RC_derivable_Cre F t l HF) (RC_derivable_Cre G t m HG)).
  - exact (derivable_pt_lim_plus _ _ t _ _ (RC_derivable_Cim F t l HF) (RC_derivable_Cim G t m HG)).
Qed.

Lemma RC_derivable_mult_l (c : C) (F : R -> C) (t : R) (l : C) :
  RC_derivable_pt_lim F t l -> RC_derivable_pt_lim (fun u => c * F u)%C t (c * l)%C.
Proof.
  intro HF.
  pose proof (RC_derivable_Cre F t l HF) as H1. pose proof (RC_derivable_Cim F t l HF) as H2.
  apply RC_derivable_of_re_im.
  - exact (derivable_pt_lim_minus _ _ t _ _ (derivable_pt_lim_scal _ (Cre c) t _ H1)
      (derivable_pt_lim_scal _ (Cim c) t _ H2)).
  - exact (derivable_pt_lim_plus _ _ t _ _ (derivable_pt_lim_scal _ (Cre c) t _ H2)
      (derivable_pt_lim_scal _ (Cim c) t _ H1)).
Qed.

(* The chain rule for a holomorphic function along a differentiable path. *)
Theorem RC_derivable_comp (g : C -> C) (gamma : R -> C) (t : R) (l1 l2 : C) :
  RC_derivable_pt_lim gamma t l1 -> Canalysis_def.derivable_pt_lim g (gamma t) l2 ->
  RC_derivable_pt_lim (fun u => g (gamma u)) t (l2 * l1)%C.
Proof.
  intros Hgamma Hg eps Heps.
  set (K := Cnorm l1 + 1). set (L := Cnorm l2).
  assert (HK : 0 < K) by (unfold K; pose proof (Cnorm_pos l1); lra).
  assert (HL : 0 <= L) by apply Cnorm_pos.
  destruct (Hg (eps / (2 * K)) ltac:(apply Rdiv_lt_0_compat; lra)) as [dg Hdg].
  set (e2 := Rmin 1 (eps / (2 * (L + 1)))).
  assert (He2 : 0 < e2) by (apply Rmin_pos; [lra | apply Rdiv_lt_0_compat; lra]).
  assert (He2L : L * e2 < eps / 2).
  { apply Rle_lt_trans with (L * (eps / (2 * (L + 1)))).
    - apply Rmult_le_compat_l; [exact HL | apply Rmin_r].
    - assert (Hx : L * (eps / (2 * (L + 1))) = eps / 2 - eps / (2 * (L + 1)))
        by (field; lra).
      assert (Hy : 0 < eps / (2 * (L + 1))) by (apply Rdiv_lt_0_compat; lra).
      lra. }
  destruct (Hgamma e2 He2) as [dγ [Hdγ Hq]].
  exists (Rmin dγ (dg / K)). split; [apply Rmin_pos; [lra | apply Rdiv_lt_0_compat;
    [apply cond_pos | lra]] |].
  intros h Hh Hhd.
  assert (Hh1 : Rabs h < dγ) by (eapply Rlt_le_trans; [exact Hhd | apply Rmin_l]).
  assert (Hh2 : Rabs h < dg / K) by (eapply Rlt_le_trans; [exact Hhd | apply Rmin_r]).
  set (q := Cscal (/ h) (gamma (t + h)%R - gamma t)).
  specialize (Hq h Hh Hh1). fold q in Hq.
  assert (Hqle : Cnorm q <= K).
  { unfold K. replace q with ((q - l1) + l1)%C by ring.
    eapply Rle_trans; [apply Cnorm_triang |]. pose proof (Rmin_l 1 (eps / (2 * (L + 1)))).
    fold e2 in H. lra. }
  set (k := (gamma (t + h)%R - gamma t)%C).
  assert (Hk : k = Cscal h q).
  { unfold q, k. rewrite <- Cscal_assoc, Rinv_r, Cscal_1 by exact Hh. reflexivity. }
  destruct (Ceq_dec k Cdefinitions.C0) as [Hk0 | Hk0].
  - (* the path does not move: the quotient for [g] vanishes *)
    assert (Hg0 : g (gamma (t + h)%R) = g (gamma t)).
    { replace (gamma (t + h)%R) with (k + gamma t)%C by (unfold k; ring).
      rewrite Hk0, Cadd_0_l. reflexivity. }
    assert (Hq0 : q = Cdefinitions.C0).
    { assert (Hq' : q = Cscal (/ h) k).
      { rewrite Hk, <- Cscal_assoc, Rinv_l, Cscal_1 by exact Hh. reflexivity. }
      rewrite Hq', Hk0. unfold Cscal, Cdefinitions.C0, R_R_to_C. simpl. f_equal; ring. }
    rewrite Hg0. unfold Cminus. rewrite Cadd_opp_r.
    replace (Cscal (/ h) Cdefinitions.C0 + - (l2 * l1))%C with (l2 * (q - l1))%C.
    + rewrite Cnorm_Cmult. fold L.
      apply Rle_lt_trans with (L * e2); [apply Rmult_le_compat_l; [exact HL | lra] | lra].
    + rewrite Hq0. CusingR; ring.
  - assert (Hkn : Cnorm k < dg).
    { rewrite Hk, Cnorm_mult.
      apply Rle_lt_trans with (Rabs h * K); [apply Rmult_le_compat_l; [apply Rabs_pos | exact Hqle] |].
      apply Rmult_lt_reg_r with (/ K); [apply Rinv_0_lt_compat; exact HK |].
      rewrite Rmult_assoc, Rinv_r, Rmult_1_r by lra. exact Hh2. }
    specialize (Hdg k Hk0 Hkn).
    set (D := ((g (gamma t + k) - g (gamma t)) / k)%C) in Hdg.
    assert (Hgk : (gamma t + k)%C = gamma (t + h)%R) by (unfold k; ring).
    assert (Hsplit : (Cscal (/ h) (g (gamma (t + h)%R) - g (gamma t)) - l2 * l1)%C =
                     ((D - l2) * q + l2 * (q - l1))%C).
    { unfold D. rewrite Hgk. rewrite Cscal_IRC. unfold q. rewrite Cscal_IRC.
      fold k. unfold Cdiv. field. exact Hk0. }
    rewrite Hsplit.
    eapply Rle_lt_trans; [apply Cnorm_triang |]. rewrite !Cnorm_Cmult. fold L.
    assert (H1 : Cnorm (D - l2)%C * Cnorm q <= eps / (2 * K) * K).
    { apply Rmult_le_compat; [apply Cnorm_pos | apply Cnorm_pos | lra | exact Hqle]. }
    assert (H2 : L * Cnorm (q - l1)%C <= L * e2).
    { apply Rmult_le_compat_l; [exact HL | lra]. }
    replace (eps / (2 * K) * K) with (eps / 2) in H1 by (field; lra).
    lra.
Qed.

Lemma RC_derivable_segment (z1 z2 : C) (t : R) :
  RC_derivable_pt_lim (fun u => z1 + IRC u * (z2 - z1))%C t (z2 - z1)%C.
Proof.
  intros eps Heps. exists 1. split; [lra |]. intros h Hh _.
  replace (Cscal (/ h) (z1 + IRC (t + h) * (z2 - z1) - (z1 + IRC t * (z2 - z1))) - (z2 - z1))%C
    with Cdefinitions.C0.
  - rewrite Cnorm_C0. exact Heps.
  - rewrite Cscal_IRC. CusingR; field; exact Hh.
Qed.

Lemma RC_continuous_at_segment (z1 z2 : C) (t : R) :
  RC_continuous_at (fun u => z1 + IRC u * (z2 - z1))%C t.
Proof. exact (RC_continuous_at_of_derivable _ t _ (RC_derivable_segment z1 z2 t)). Qed.

(* Continuous functions on a compact interval are bounded. *)
Lemma RC_bounded_on (f : R -> C) (a b : R) :
  a <= b -> (forall t, a <= t <= b -> RC_continuous_at f t) ->
  exists M, forall t, a <= t <= b -> Cnorm (f t) <= M.
Proof.
  intros Hab Hc.
  assert (Hn : forall t, a <= t <= b -> continuity_pt (fun u => Cnorm (f u)) t).
  { intros t Ht eps Heps. destruct (Hc t Ht eps Heps) as [d [Hd Hu]].
    exists d. split; [lra |]. intros u [_ Hut]. simpl in *. unfold R_dist in *.
    eapply Rle_lt_trans; [| apply (Hu u Hut)].
    rewrite Cnorm_minus_sym. rewrite Rabs_minus_sym. apply Cnorm_triang_rev. }
  destruct (continuity_ab_maj (fun u => Cnorm (f u)) a b Hab Hn) as [x [Hx _]].
  exists (Cnorm (f x)). exact Hx.
Qed.

(** * Affine changes of variable *)

Local Lemma affine_image_between (alpha beta a b t : R) :
  Rmin a b <= t <= Rmax a b ->
  Rmin (alpha * a + beta) (alpha * b + beta) <= alpha * t + beta <=
    Rmax (alpha * a + beta) (alpha * b + beta).
Proof.
  intros Ht. unfold Rmin, Rmax in *.
  destruct (Rle_dec 0 alpha); destruct (Rle_dec a b);
    destruct (Rle_dec (alpha * a + beta) (alpha * b + beta)); split; nra.
Qed.

Local Lemma derivable_pt_lim_affine (alpha beta t : R) :
  derivable_pt_lim (fun u => alpha * u + beta) t alpha.
Proof.
  intros eps Heps. exists (mkposreal 1 Rlt_0_1). intros h Hh _.
  replace ((alpha * (t + h) + beta - (alpha * t + beta)) / h - alpha) with 0
    by (field; exact Hh).
  rewrite Rabs_R0. exact Heps.
Qed.

Lemma Rint_affine_subst (f : R -> R) (alpha beta a b I : R) :
  (forall u, Rmin (alpha * a + beta) (alpha * b + beta) <= u <=
     Rmax (alpha * a + beta) (alpha * b + beta) -> continuity_pt f u) ->
  Rint f (alpha * a + beta) (alpha * b + beta) I ->
  Rint (fun t => alpha * f (alpha * t + beta)) a b I.
Proof.
  intros Hc HI.
  set (m := Rmin (alpha * a + beta) (alpha * b + beta)) in *.
  set (M := Rmax (alpha * a + beta) (alpha * b + beta)) in *.
  assert (Hm : m <= M) by (unfold m, M; eapply Rle_trans; [apply Rmin_l | apply Rmax_l]).
  assert (Hc' : forall x, m <= x <= M -> continuity_pt f x) by exact Hc.
  set (Phi := primitive Hm (FTC_P1 Hm Hc')).
  assert (HPhi : forall x, m <= x <= M -> derivable_pt_lim Phi x (f x)).
  { intros x Hx. exact (RiemannInt_P28 Hm Hc' Hx). }
  assert (HA := Rint_derive2 Phi (alpha * a + beta) (alpha * b + beta) f HPhi Hc).
  rewrite (Rint_uniqueness _ _ _ _ _ HI HA).
  apply (Rint_derive2 (fun t => Phi (alpha * t + beta)) a b
    (fun t => alpha * f (alpha * t + beta))).
  - intros t Ht. pose proof (affine_image_between alpha beta a b t Ht) as Hi.
    unfold derivable_pt_abs. rewrite Rmult_comm.
    exact (derivable_pt_lim_comp (fun u => alpha * u + beta) Phi t alpha (f (alpha * t + beta))
      (derivable_pt_lim_affine alpha beta t) (HPhi _ Hi)).
  - intros t Ht. pose proof (affine_image_between alpha beta a b t Ht) as Hi.
    apply (continuity_pt_mult (fct_cte alpha) (fun t => f (alpha * t + beta)) t).
    + apply continuity_pt_const. intros x y. reflexivity.
    + apply (continuity_pt_comp (fun u => alpha * u + beta) f t).
      * apply derivable_continuous_pt. exists alpha. exact (derivable_pt_lim_affine alpha beta t).
      * exact (Hc' _ Hi).
Qed.

Lemma CRint_affine_subst (f : R -> C) (alpha beta a b : R) (I : C) :
  (forall u, Rmin (alpha * a + beta) (alpha * b + beta) <= u <=
     Rmax (alpha * a + beta) (alpha * b + beta) -> RC_continuous_at f u) ->
  CRint f (alpha * a + beta) (alpha * b + beta) I ->
  CRint (fun t => Cscal alpha (f (alpha * t + beta))) a b I.
Proof.
  intros Hc [[H1] [H2]]. split; constructor.
  - exact (Rint_affine_subst (fun u => Cre (f u)) alpha beta a b _
      (fun u Hu => RC_continuous_at_Cre f u (Hc u Hu)) H1).
  - exact (Rint_affine_subst (fun u => Cim (f u)) alpha beta a b _
      (fun u Hu => RC_continuous_at_Cim f u (Hc u Hu)) H2).
Qed.

(** * Hilbert pairs: rotation, real multiples and translation

    Source: PDE/Analysis/Fourier/HilbertTransform/RealPair.lean ([IsHilbertPair.rotate],
    [IsHilbertPair.const_mul]) and RealPair/Translation.lean ([IsHilbertPair.translate]) of
    PDEAtlas. In the Fourier-side model of complex L^2(R) of [PDEFourier] each of them comes
    from an operation on the approximants of [f]:

    - [hilbertTransform] applied twice multiplies them by [hilbertSymbol ξ ^ 2], which is [-1]
      away from [ξ = 0], and a single point does not change the inverse Fourier integrals;
    - the real multiple [a f] multiplies them by [a];
    - the translate [f (· - a)] multiplies them by [e(-a ξ)], since
      [e(x ξ) e(-a ξ) = e((x - a) ξ)].

    The last two are instances of [l2_mult]: multiplication of the approximants by a bounded
    function of constant modulus with Riemann integrable real and imaginary parts. *)

From Stdlib Require Import Reals Lra Lia Classical FunctionalExtensionality.
From Coqtail.Complex Require Import Complex Csequence Csequence_facts.
From Coqtail.Reals Require Import Rintegral.
From PDEPort Require Import PDEBase PDEComplexIntegral PDERiemannFacts PDEFourier.

Local Abbreviation C := Cdefinitions.C.
Local Open Scope R_scope.

(** ** Multipliers of approximants *)

(* Bounded, with Riemann integrable real and imaginary parts on every compact interval. *)
Definition Multiplier (h : R -> C) : Prop :=
  (exists M, forall xi, Cnorm (h xi) <= M) /\
  (forall a b, RI (fun xi => Cre (h xi)) a b /\ RI (fun xi => Cim (h xi)) a b).

Lemma approximant_mult (h g : R -> C) (B : R) :
  Multiplier h -> Approximant g B -> Approximant (fun xi => (h xi * g xi)%C) B.
Proof.
  intros [[Mh HMh] Hh] [Hz [[Mg HMg] Hg]]. split; [| split].
  - intros xi Hxi. rewrite (Hz xi Hxi). apply Cmult_0_r.
  - exists (Mh * Mg). intro xi. rewrite Cnorm_Cmult.
    apply Rmult_le_compat; [apply Cnorm_pos | apply Cnorm_pos | apply HMh | apply HMg].
  - intros a b. destruct (Hh a b) as [[ph1] [ph2]]. destruct (Hg a b) as [[pg1] [pg2]].
    assert (B1 : forall t, Rabs (Cre (h t)) <= Mh).
    { intro t. eapply Rle_trans; [apply Cre_le_Cnorm | apply HMh]. }
    assert (B2 : forall t, Rabs (Cim (h t)) <= Mh).
    { intro t. eapply Rle_trans; [apply Cim_le_Cnorm | apply HMh]. }
    assert (B3 : forall t, Rabs (Cre (g t)) <= Mg).
    { intro t. eapply Rle_trans; [apply Cre_le_Cnorm | apply HMg]. }
    assert (B4 : forall t, Rabs (Cim (g t)) <= Mg).
    { intro t. eapply Rle_trans; [apply Cim_le_Cnorm | apply HMg]. }
    pose proof (Riemann_integrable_mult (fun t => Cre (h t)) (fun t => Cre (g t)) a b Mh Mg
      (fun t _ => B1 t) (fun t _ => B3 t) ph1 pg1) as p11.
    pose proof (Riemann_integrable_mult (fun t => Cim (h t)) (fun t => Cim (g t)) a b Mh Mg
      (fun t _ => B2 t) (fun t _ => B4 t) ph2 pg2) as p22.
    pose proof (Riemann_integrable_mult (fun t => Cre (h t)) (fun t => Cim (g t)) a b Mh Mg
      (fun t _ => B1 t) (fun t _ => B4 t) ph1 pg2) as p12.
    pose proof (Riemann_integrable_mult (fun t => Cim (h t)) (fun t => Cre (g t)) a b Mh Mg
      (fun t _ => B2 t) (fun t _ => B3 t) ph2 pg1) as p21.
    split; constructor.
    + apply (Riemann_integrable_eq_compat
        (fun t => Cre (h t) * Cre (g t) + -1 * (Cim (h t) * Cim (g t)))).
      * intros t _. cbv beta. destruct (h t) as [h1 h2], (g t) as [g1 g2]. simpl. ring.
      * exact (RiemannInt_P10 (-1) p11 p22).
    + apply (Riemann_integrable_eq_compat
        (fun t => Cre (h t) * Cim (g t) + 1 * (Cim (h t) * Cre (g t)))).
      * intros t _. cbv beta. destruct (h t) as [h1 h2], (g t) as [g1 g2]. simpl. ring.
      * exact (RiemannInt_P10 1 p12 p21).
Qed.

Local Lemma RI_continuous (f : R -> R) (a b : R) : continuity f -> RI f a b.
Proof.
  intro Hf. constructor. destruct (Rle_dec a b) as [Hab | Hab].
  - apply continuity_implies_RiemannInt; [exact Hab | intros x _; apply Hf].
  - apply RiemannInt_P1. apply continuity_implies_RiemannInt; [lra | intros x _; apply Hf].
Qed.

Lemma expi_add (u w : R) : expi (u + w) = (expi u * expi w)%C.
Proof.
  unfold expi. replace (2 * PI * (u + w)) with (2 * PI * u + 2 * PI * w) by ring.
  rewrite cos_plus, sin_plus. apply injective_projections; simpl; ring.
Qed.

Lemma Cnorm_sqr_expi (y : R) : Cnorm_sqr (expi y) = 1.
Proof.
  unfold Cnorm_sqr, expi. simpl.
  transitivity ((sin (2 * PI * y))² + (cos (2 * PI * y))²); [unfold Rsqr; ring |].
  apply sin2_cos2.
Qed.

Lemma Cnorm_expi (y : R) : Cnorm (expi y) = 1.
Proof. unfold Cnorm. rewrite Cnorm_sqr_expi. apply sqrt_1. Qed.

Lemma multiplier_expi (alpha : R) : Multiplier (fun xi => expi (xi * alpha)).
Proof.
  split.
  - exists 1. intro xi. rewrite Cnorm_expi. apply Rle_refl.
  - intros a b. split; apply RI_continuous.
    + change (continuity (fun xi => cos (2 * PI * (xi * alpha)))). reg.
    + change (continuity (fun xi => sin (2 * PI * (xi * alpha)))). reg.
Qed.

Lemma multiplier_const (c : C) : Multiplier (fun _ => c).
Proof.
  split.
  - exists (Cnorm c). intros _. apply Rle_refl.
  - intros a b. split; apply RI_continuous; apply continuity_const; intros x y; reflexivity.
Qed.

(** ** The inverse Fourier integrals of approximants *)

Lemma CRint_of_RI (F : R -> C) (a b : R) :
  RI (fun t => Cre (F t)) a b -> RI (fun t => Cim (F t)) a b -> CRint F a b (CInt F a b).
Proof.
  intros [pr1] [pr2]. apply CRint_CInt with (RiemannInt pr1, RiemannInt pr2).
  split; constructor; [exists pr1 | exists pr2]; reflexivity.
Qed.

Lemma CRint_point (f g : R -> C) (a b p : R) (I : C) :
  (forall x, x <> p -> g x = f x) -> CRint f a b I -> CRint g a b I.
Proof.
  intros Heq [[H1] [H2]]. split; constructor.
  - apply (Rint_point (fun t => Cre (f t)) _ a b p); [| exact H1].
    intros x Hx. cbv beta. rewrite (Heq x Hx). reflexivity.
  - apply (Rint_point (fun t => Cim (f t)) _ a b p); [| exact H2].
    intros x Hx. cbv beta. rewrite (Heq x Hx). reflexivity.
Qed.

(* The integral defining [fourierInvApprox g B x] exists. *)
Lemma fourierInvApprox_spec (g : R -> C) (B x : R) : Approximant g B ->
  CRint (fun xi => (expi (xi * x) * g xi)%C) (- B) B (fourierInvApprox g B x).
Proof.
  intro Hg. destruct (approximant_mult _ g B (multiplier_expi x) Hg) as [_ [_ Hri]].
  destruct (Hri (- B) B) as [H1 H2].
  exact (CRint_of_RI (fun xi => (expi (xi * x) * g xi)%C) (- B) B H1 H2).
Qed.

Lemma fourierInvApprox_ext (g1 g2 : R -> C) (B x : R) :
  (forall xi, g1 xi = g2 xi) -> fourierInvApprox g1 B x = fourierInvApprox g2 B x.
Proof. intro H. f_equal. apply functional_extensionality. exact H. Qed.

Lemma fourierInvApprox_mult_const (c : C) (g : R -> C) (B x : R) : Approximant g B ->
  fourierInvApprox (fun xi => (c * g xi)%C) B x = (c * fourierInvApprox g B x)%C.
Proof.
  intro Hg. unfold fourierInvApprox at 1. apply CInt_spec.
  apply (CRint_ext (fun xi => (c * (expi (xi * x) * g xi))%C)).
  - intros xi _. cbv beta. ring.
  - apply CRint_mult_l. exact (fourierInvApprox_spec g B x Hg).
Qed.

(* [hilbertSymbol ξ ^ 2 = -1] for [ξ <> 0]. *)
Lemma fourierInvApprox_hilbert_sq (g : R -> C) (B x : R) : Approximant g B ->
  fourierInvApprox (fun xi => (hilbertSymbol xi * (hilbertSymbol xi * g xi))%C) B x =
  (- fourierInvApprox g B x)%C.
Proof.
  intro Hg. unfold fourierInvApprox at 1. apply CInt_spec.
  apply (CRint_point (fun xi => (- (expi (xi * x) * g xi))%C) _ (- B) B 0).
  - intros xi Hxi. cbv beta.
    replace (hilbertSymbol xi * (hilbertSymbol xi * g xi))%C
      with ((hilbertSymbol xi * hilbertSymbol xi) * g xi)%C by ring.
    rewrite (hilbertSymbol_sq_of_ne_zero xi Hxi). ring.
  - apply CRint_opp. exact (fourierInvApprox_spec g B x Hg).
Qed.

(* [e(x ξ) e(-a ξ) = e((x - a) ξ)]. *)
Lemma fourierInvApprox_shift (g : R -> C) (B x a : R) :
  fourierInvApprox (fun xi => (expi (xi * - a) * g xi)%C) B x = fourierInvApprox g B (x - a).
Proof.
  unfold fourierInvApprox. f_equal. apply functional_extensionality. intro xi.
  replace (xi * (x - a)) with (xi * x + xi * - a) by ring. rewrite expi_add. ring.
Qed.

(** ** Limits of the inverse Fourier integrals *)

Lemma C_iota_cv_scal (c : C) (u : nat -> C) :
  C_iota (Cseq_cv (fun n => (c * u n)%C)) = (c * C_iota (Cseq_cv u))%C.
Proof.
  assert (Hm : forall l, Cseq_cv u l -> Cseq_cv (fun n => (c * u n)%C) (c * l)%C).
  { intros l Hl. exact (Cseq_cv_mult_compat (fun _ => c) u c l (Cseq_cst_cv c) Hl). }
  destruct (classic (exists l, Cseq_cv u l)) as [[l Hl] | Hn].
  - rewrite (C_iota_spec (Cseq_cv u) l Hl (fun l' Hl' => Cseq_cv_unique u l' l Hl' Hl)).
    apply C_iota_spec; [exact (Hm l Hl) |].
    intros l' Hl'. exact (Cseq_cv_unique _ l' (c * l)%C Hl' (Hm l Hl)).
  - rewrite (C_iota_empty (Cseq_cv u)); [| intros z Hz; apply Hn; exists z; exact Hz].
    destruct (Ceq_dec c C0) as [Hc | Hc].
    + subst c. replace (C0 * (0, 0))%C with C0 by ring.
      assert (H0 : Cseq_cv (fun n => (C0 * u n)%C) C0).
      { apply (Cseq_cv_eq_compat (fun _ => C0)); [intro n; ring | apply Cseq_cst_cv]. }
      apply C_iota_spec; [exact H0 |].
      intros z Hz. exact (Cseq_cv_unique _ z C0 Hz H0).
    + rewrite C_iota_empty.
      * destruct c as [c1 c2]. apply injective_projections; simpl; ring.
      * intros z Hz. apply Hn. exists (/ c * z)%C.
        apply (Cseq_cv_eq_compat (fun n => (/ c * (c * u n))%C)).
        -- intro n. field. exact Hc.
        -- exact (Cseq_cv_mult_compat (fun _ => (/ c)%C) (fun n => (c * u n)%C) (/ c)%C z
             (Cseq_cst_cv (/ c)%C) Hz).
Qed.

Lemma C_iota_cv_opp (u : nat -> C) :
  C_iota (Cseq_cv (fun n => (- u n)%C)) = (- C_iota (Cseq_cv u))%C.
Proof.
  replace (fun n => (- u n)%C) with (fun n => (- C1 * u n)%C)
    by (apply functional_extensionality; intro n; ring).
  rewrite C_iota_cv_scal. ring.
Qed.

(** ** Null sets *)

Lemma null_mono (N N' : R -> Prop) : (forall x, N x -> N' x) -> null N' -> null N.
Proof.
  intros Hsub HN eps Heps. destruct (HN eps Heps) as [a [b [Hab [Hcov Hsum]]]].
  exists a, b. split; [exact Hab | split; [| exact Hsum]].
  intros x Hx. exact (Hcov x (Hsub x Hx)).
Qed.

Lemma null_shift (N : R -> Prop) (c : R) : null N -> null (fun x => N (x - c)).
Proof.
  intros HN eps Heps. destruct (HN eps Heps) as [a [b [Hab [Hcov Hsum]]]].
  exists (fun k => a k + c), (fun k => b k + c). split; [| split].
  - intro k. specialize (Hab k). cbv beta. lra.
  - intros x Hx. destruct (Hcov (x - c) Hx) as [k Hk]. exists k. cbv beta. lra.
  - intro n. eapply Rle_trans; [| exact (Hsum n)]. right.
    apply sum_eq. intros i _. cbv beta. ring.
Qed.

Local Lemma IRC_Rmult (a w : R) : IRC (a * w) = (IRC a * IRC w)%C.
Proof. unfold IRC, R_R_to_C. apply injective_projections; simpl; ring. Qed.

Local Lemma IRC_Ropp (w : R) : IRC (- w) = (- IRC w)%C.
Proof. unfold IRC, R_R_to_C. apply injective_projections; simpl; ring. Qed.

(** ** Multiplying the approximants by a function of constant modulus *)

Definition ConstModulus (h : R -> C) : Prop :=
  Multiplier h /\ exists k, forall xi, Cnorm_sqr (h xi) = k.

Local Lemma Cnorm_sqr_mult_minus (c z w : C) :
  Cnorm_sqr (c * z - c * w)%C = Cnorm_sqr c * Cnorm_sqr (z - w)%C.
Proof. destruct c as [c1 c2], z as [z1 z2], w as [w1 w2]. unfold Cnorm_sqr. simpl. ring. Qed.

Local Lemma Cnorm_sqr_nonneg (z : C) : 0 <= Cnorm_sqr z.
Proof. destruct z as [x y]. unfold Cnorm_sqr. simpl. apply Cnorm_sqr_pos. Qed.

Lemma mult_cauchy (h : R -> C) (f : ComplexL2) : ConstModulus h ->
  exists K, forall n, exists I,
  inhabited (Rint (fun xi => Cnorm_sqr (h xi * l2_seq f (S n) xi - h xi * l2_seq f n xi)%C)
    (- Rmax (l2_bound f n) (l2_bound f (S n))) (Rmax (l2_bound f n) (l2_bound f (S n))) I) /\
  I <= K * (/ 4) ^ n.
Proof.
  intros [_ [k Hk]]. destruct (l2_cauchy f) as [K HK]. exists (k * K). intro n.
  destruct (HK n) as [I [[HI] Hle]]. exists (k * I). split.
  - constructor.
    apply (Rint_eq_compat
      (fct_cte k * (fun xi => Cnorm_sqr (l2_seq f (S n) xi - l2_seq f n xi)%C))%F).
    + intros xi _. unfold mult_fct, fct_cte. rewrite <- (Hk xi). apply Cnorm_sqr_mult_minus.
    + exact (Rint_scalar_mult_compat_l _ _ _ _ k HI).
  - rewrite Rmult_assoc. apply Rmult_le_compat_l; [| exact Hle].
    rewrite <- (Hk 0). apply Cnorm_sqr_nonneg.
Qed.

(* The element whose approximants are those of [f] multiplied by [h]. *)
Definition l2_mult (h : R -> C) (Hh : ConstModulus h) (f : ComplexL2) : ComplexL2 :=
  mkComplexL2 (fun n xi => (h xi * l2_seq f n xi)%C) (l2_bound f)
    (fun n => approximant_mult h (l2_seq f n) (l2_bound f n) (proj1 Hh) (l2_approximant f n))
    (mult_cauchy h f Hh).

Lemma constModulus_const (c : C) : ConstModulus (fun _ => c).
Proof. split; [apply multiplier_const | exists (Cnorm_sqr c); intros _; reflexivity]. Qed.

Lemma constModulus_expi (alpha : R) : ConstModulus (fun xi => expi (xi * alpha)).
Proof. split; [apply multiplier_expi | exists 1; intro xi; apply Cnorm_sqr_expi]. Qed.

Lemma l2coe_const_mul (c : C) (f : ComplexL2) (x : R) :
  l2coe (l2_mult (fun _ => c) (constModulus_const c) f) x = (c * l2coe f x)%C.
Proof.
  unfold l2coe, l2_mult. cbn [l2_seq l2_bound].
  transitivity (C_iota (Cseq_cv (fun n =>
    (c * fourierInvApprox (l2_seq f n) (l2_bound f n) x)%C))).
  - f_equal. f_equal. apply functional_extensionality. intro n.
    apply fourierInvApprox_mult_const. apply l2_approximant.
  - apply C_iota_cv_scal.
Qed.

Lemma l2coe_hilbert_const_mul (c : C) (f : ComplexL2) (x : R) :
  l2coe (hilbertTransform (l2_mult (fun _ => c) (constModulus_const c) f)) x =
  (c * l2coe (hilbertTransform f) x)%C.
Proof.
  unfold l2coe, hilbertTransform, l2_mult. cbn [l2_seq l2_bound].
  transitivity (C_iota (Cseq_cv (fun n =>
    (c * fourierInvApprox (fun xi => (hilbertSymbol xi * l2_seq f n xi)%C) (l2_bound f n) x)%C))).
  - f_equal. f_equal. apply functional_extensionality. intro n.
    transitivity (fourierInvApprox (fun xi => (c * (hilbertSymbol xi * l2_seq f n xi))%C)
      (l2_bound f n) x).
    + apply fourierInvApprox_ext. intro xi. cbv beta. ring.
    + apply fourierInvApprox_mult_const. apply hilbert_approximant. apply l2_approximant.
  - apply C_iota_cv_scal.
Qed.

Lemma l2coe_translate (a : R) (f : ComplexL2) (x : R) :
  l2coe (l2_mult (fun xi => expi (xi * - a)) (constModulus_expi (- a)) f) x = l2coe f (x - a).
Proof.
  unfold l2coe, l2_mult. cbn [l2_seq l2_bound]. f_equal. f_equal.
  apply functional_extensionality. intro n. apply fourierInvApprox_shift.
Qed.

Lemma l2coe_hilbert_translate (a : R) (f : ComplexL2) (x : R) :
  l2coe (hilbertTransform (l2_mult (fun xi => expi (xi * - a)) (constModulus_expi (- a)) f)) x =
  l2coe (hilbertTransform f) (x - a).
Proof.
  unfold l2coe, hilbertTransform, l2_mult. cbn [l2_seq l2_bound]. f_equal. f_equal.
  apply functional_extensionality. intro n.
  transitivity (fourierInvApprox
    (fun xi => (expi (xi * - a) * (hilbertSymbol xi * l2_seq f n xi))%C) (l2_bound f n) x).
  - apply fourierInvApprox_ext. intro xi. cbv beta. ring.
  - apply fourierInvApprox_shift.
Qed.

Lemma l2coe_hilbert_hilbert (f : ComplexL2) (x : R) :
  l2coe (hilbertTransform (hilbertTransform f)) x = (- l2coe f x)%C.
Proof.
  unfold l2coe, hilbertTransform. cbn [l2_seq l2_bound].
  transitivity (C_iota (Cseq_cv (fun n =>
    (- fourierInvApprox (l2_seq f n) (l2_bound f n) x)%C))).
  - f_equal. f_equal. apply functional_extensionality. intro n.
    apply fourierInvApprox_hilbert_sq. apply l2_approximant.
  - apply C_iota_cv_opp.
Qed.

(** ** Rotation, real multiples and translation of Hilbert pairs *)

(* PDE.Analysis.IsHilbertPair.rotate *)
Theorem IsHilbertPair_rotate (omega v : R -> R) :
  IsHilbertPair omega v -> IsHilbertPair v (fun x => - omega x).
Proof.
  intros [f [Hw Hv]]. exists (hilbertTransform f). split; [exact Hv |].
  apply (null_mono _ (fun x => IRC (omega x) <> l2coe f x)); [| exact Hw].
  intros x Hx Heq. cbv beta in Hx. apply Hx.
  rewrite l2coe_hilbert_hilbert, IRC_Ropp, Heq. reflexivity.
Qed.

(* PDE.Analysis.IsHilbertPair.const_mul *)
Theorem IsHilbertPair_const_mul (a : R) (omega v : R -> R) :
  IsHilbertPair omega v -> IsHilbertPair (fun x => a * omega x) (fun x => a * v x).
Proof.
  intros [f [Hw Hv]]. exists (l2_mult (fun _ => IRC a) (constModulus_const (IRC a)) f). split.
  - apply (null_mono _ (fun x => IRC (omega x) <> l2coe f x)); [| exact Hw].
    intros x Hx Heq. cbv beta in Hx. apply Hx.
    rewrite l2coe_const_mul, IRC_Rmult, Heq. reflexivity.
  - apply (null_mono _ (fun x => IRC (v x) <> l2coe (hilbertTransform f) x)); [| exact Hv].
    intros x Hx Heq. cbv beta in Hx. apply Hx.
    rewrite l2coe_hilbert_const_mul, IRC_Rmult, Heq. reflexivity.
Qed.

(* PDE.Analysis.IsHilbertPair.translate *)
Theorem IsHilbertPair_translate (omega v : R -> R) (a : R) :
  IsHilbertPair omega v -> IsHilbertPair (fun x => omega (x - a)) (fun x => v (x - a)).
Proof.
  intros [f [Hw Hv]].
  exists (l2_mult (fun xi => expi (xi * - a)) (constModulus_expi (- a)) f). split.
  - apply (null_mono _ (fun x => IRC (omega (x - a)) <> l2coe f (x - a))).
    + intros x Hx. cbv beta in Hx |- *. rewrite <- l2coe_translate. exact Hx.
    + exact (null_shift (fun y => IRC (omega y) <> l2coe f y) a Hw).
  - apply (null_mono _ (fun x => IRC (v (x - a)) <> l2coe (hilbertTransform f) (x - a))).
    + intros x Hx. cbv beta in Hx |- *. rewrite <- l2coe_hilbert_translate. exact Hx.
    + exact (null_shift (fun y => IRC (v y) <> l2coe (hilbertTransform f) y) a Hv).
Qed.

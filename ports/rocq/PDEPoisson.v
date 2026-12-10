(** * The Poisson kernel and its x-derivative as Hilbert pairs

    Source: PDE/Analysis/Fourier/HilbertTransform/RealPair/Poisson.lean
    ([isHilbertPair_poisson]) and RealPair/Poisson/Derivative.lean
    ([isHilbertPair_deriv_poisson]) of PDEAtlas.

    For [ε > 0] the Fourier transform of the Poisson kernel [ε / (ε^2 + x^2)] is
    [π e^(-2πε|ξ|)], and that of its x-derivative is [2πiξ π e^(-2πε|ξ|)]. The element of
    [ComplexL2] used for each pair has as approximants the truncations of this Fourier
    transform to [[-n/ε, n/ε]]. Beyond [n/ε] the transform is at most a multiple of
    [e^(-2πn)], which gives the rapid Cauchy bound of [ComplexL2]. The inverse Fourier
    integrals of the truncations, and of the truncations multiplied by [hilbertSymbol], are
    integrals of [e^(tw)] and [t e^(tw)] for complex [w], computed in closed form; they
    converge at every [x] to the kernel and to its conjugate. So both equalities hold at
    every point, in particular almost everywhere.

    The source proves the derivative pair from the Poisson pair through
    [IsHilbertPair.deriv]; here it is proved directly on the Fourier side, in the same way
    as the Poisson pair. *)

From Stdlib Require Import Reals Lra Lia Classical FunctionalExtensionality.
From Coqtail.Complex Require Import Complex Csequence Csequence_facts.
From Coqtail.Reals Require Import Rintegral.
From Coqtail.Complex Require Canalysis_def Canalysis_deriv.
From Coqtail.Complex Require Import Cpser_def Cpser_base_facts Cpser_facts Cexp.
From PDEPort Require Import PDEBase PDEComplexIntegral PDERiemannFacts PDEFourier
  PDEHilbertPair.

Local Abbreviation C := Cdefinitions.C.
Local Open Scope R_scope.

(** ** The complex exponential along real lines *)

Lemma exp_le_compat (x y : R) : x <= y -> exp x <= exp y.
Proof.
  intro H. destruct (Rle_lt_or_eq_dec x y H) as [Hlt | ->];
    [left; apply exp_increasing; exact Hlt | lra].
Qed.

Lemma Cnorm_Cexp (z : C) : Cnorm (Cexp z) = exp (Cre z).
Proof.
  destruct z as [x y]. change (exp (Cre (x, y))) with (exp x).
  replace (x, y) with (IRC x + (0 +i y))%C by (unfold IRC, Cadd, R_R_to_C; simpl; f_equal; ring).
  rewrite Cexp_add, Cexp_exp_compat, Cexp_trigo_compat, Cnorm_Cmult, Cnorm_IRC_Rabs.
  rewrite Rabs_pos_eq by (left; apply exp_pos).
  assert (H : Cnorm (cos y +i sin y) = 1).
  { unfold Cnorm. replace (Cnorm_sqr (cos y +i sin y)) with 1; [apply sqrt_1 |].
    unfold Cnorm_sqr. simpl. pose proof (sin2_cos2 y) as Hsc. unfold Rsqr in Hsc. lra. }
  rewrite H. ring.
Qed.

Lemma Cexp_continuity (z : C) : Canalysis_def.continuity_pt Cexp z.
Proof.
  exact (Canalysis_deriv.derivable_continuous_pt Cexp z (exist _ _ (derivable_pt_lim_Cexp z))).
Qed.

Lemma RC_continuous_at_IRC (g : R -> R) (t : R) :
  continuity_pt g t -> RC_continuous_at (fun u => IRC (g u)) t.
Proof.
  intro Hg. apply RC_continuous_at_of_re_im; [exact Hg |].
  apply continuity_pt_const. intros x y. reflexivity.
Qed.

Lemma RC_continuous_at_Cexp_lin (w : C) (h : R -> R) (t : R) :
  continuity_pt h t -> RC_continuous_at (fun u => Cexp (IRC (h u) * w)) t.
Proof.
  intro Hh. apply (RC_continuous_at_comp Cexp (fun u => IRC (h u) * w)%C t).
  - apply RC_continuous_at_mult; [exact (RC_continuous_at_IRC h t Hh) | apply RC_continuous_at_const].
  - apply Cexp_continuity.
Qed.

Lemma RC_derivable_ext (F G : R -> C) (t : R) (l : C) :
  (forall u, F u = G u) -> RC_derivable_pt_lim F t l -> RC_derivable_pt_lim G t l.
Proof.
  intros HFG HF eps Heps. destruct (HF eps Heps) as [d [Hd H]]. exists d. split; [exact Hd |].
  intros h Hh Hhd. rewrite <- !HFG. exact (H h Hh Hhd).
Qed.

Lemma RC_derivable_IRC (g : R -> R) (t l : R) :
  derivable_pt_lim g t l -> RC_derivable_pt_lim (fun u => IRC (g u)) t (IRC l).
Proof. intro Hg. apply RC_derivable_of_re_im; simpl; [exact Hg | apply derivable_pt_lim_const]. Qed.

Lemma RC_derivable_Cexp_lin (w : C) (h : R -> R) (t l : R) : derivable_pt_lim h t l ->
  RC_derivable_pt_lim (fun u => Cexp (IRC (h u) * w)) t (Cexp (IRC (h t) * w) * (IRC l * w))%C.
Proof.
  intro Hh. apply (RC_derivable_comp Cexp (fun u => IRC (h u) * w)%C t (IRC l * w)%C).
  - apply (RC_derivable_ext (fun u => w * IRC (h u))%C); [intro u; ring |].
    replace (IRC l * w)%C with (w * IRC l)%C by ring.
    apply RC_derivable_mult_l. exact (RC_derivable_IRC h t l Hh).
  - apply derivable_pt_lim_Cexp.
Qed.

Lemma RC_derivable_eq (F : R -> C) (t : R) (l l' : C) :
  RC_derivable_pt_lim F t l -> l = l' -> RC_derivable_pt_lim F t l'.
Proof. intros H <-. exact H. Qed.

(* The product rule. *)
Lemma RC_derivable_mult (F G : R -> C) (t : R) (l m : C) :
  RC_derivable_pt_lim F t l -> RC_derivable_pt_lim G t m ->
  RC_derivable_pt_lim (fun u => F u * G u)%C t (l * G t + F t * m)%C.
Proof.
  intros HF HG.
  pose proof (RC_derivable_Cre F t l HF) as H1. pose proof (RC_derivable_Cim F t l HF) as H2.
  pose proof (RC_derivable_Cre G t m HG) as H3. pose proof (RC_derivable_Cim G t m HG) as H4.
  apply RC_derivable_of_re_im.
  - replace (Cre (l * G t + F t * m)%C) with
      (Cre l * Cre (G t) + Cre (F t) * Cre m - (Cim l * Cim (G t) + Cim (F t) * Cim m))
      by (simpl; ring).
    exact (derivable_pt_lim_minus _ _ t _ _ (derivable_pt_lim_mult _ _ t _ _ H1 H3)
      (derivable_pt_lim_mult _ _ t _ _ H2 H4)).
  - replace (Cim (l * G t + F t * m)%C) with
      (Cre l * Cim (G t) + Cre (F t) * Cim m + (Cim l * Cre (G t) + Cim (F t) * Cre m))
      by (simpl; ring).
    exact (derivable_pt_lim_plus _ _ t _ _ (derivable_pt_lim_mult _ _ t _ _ H1 H4)
      (derivable_pt_lim_mult _ _ t _ _ H2 H3)).
Qed.

Local Lemma IRC_mult (a b : R) : IRC (a * b) = (IRC a * IRC b)%C.
Proof. unfold IRC, R_R_to_C. apply injective_projections; simpl; ring. Qed.

Local Lemma IRC_opp (a : R) : IRC (- a) = (- IRC a)%C.
Proof. unfold IRC, R_R_to_C. apply injective_projections; simpl; ring. Qed.

Lemma Cexp_pair (u v : R) : Cexp (R_R_to_C u v) = R_R_to_C (exp u * cos v) (exp u * sin v).
Proof.
  replace (R_R_to_C u v) with (IRC u + (0 +i v))%C
    by (unfold IRC, Cadd, R_R_to_C; simpl; f_equal; ring).
  rewrite Cexp_add, Cexp_exp_compat, Cexp_trigo_compat.
  unfold IRC, R_R_to_C. apply injective_projections; simpl; ring.
Qed.

(* [e(ξx) e^(kξ) = exp(ξ (k + 2πix))]. *)
Lemma expi_mul_exp (xi x k : R) :
  (expi (xi * x) * IRC (exp (k * xi)))%C = Cexp (IRC xi * R_R_to_C k (2 * PI * x)).
Proof.
  replace (IRC xi * R_R_to_C k (2 * PI * x))%C with (R_R_to_C (k * xi) (2 * PI * (xi * x)))
    by (unfold IRC, R_R_to_C; apply injective_projections; simpl; ring).
  rewrite Cexp_pair. unfold expi, IRC, R_R_to_C. apply injective_projections; simpl; ring.
Qed.

Lemma Cexp_IRC0 (w : C) : Cexp (IRC 0 * w) = C1.
Proof.
  replace (IRC 0 * w)%C with C0; [apply Cexp_0 |].
  destruct w as [w1 w2]. unfold IRC, R_R_to_C, C0. apply injective_projections; simpl; ring.
Qed.

(** ** Integrals of [e^(tw)] and [t e^(tw)] *)

Lemma CRint_exp_lin (w : C) (a b : R) : w <> C0 -> a <= b ->
  CRint (fun t => Cexp (IRC t * w)) a b ((Cexp (IRC b * w) - Cexp (IRC a * w)) / w)%C.
Proof.
  intros Hw Hab.
  replace ((Cexp (IRC b * w) - Cexp (IRC a * w)) / w)%C
    with (/ w * Cexp (IRC b * w) - / w * Cexp (IRC a * w))%C by (unfold Cdiv; ring).
  apply (CRint_derive (fun u => / w * Cexp (IRC u * w))%C (fun t => Cexp (IRC t * w)) a b Hab).
  - intros t _.
    pose proof (RC_derivable_mult_l (/ w) _ t _
      (RC_derivable_Cexp_lin w (fun u => u) t 1 (derivable_pt_lim_id t))) as HD.
    replace (Cexp (IRC t * w)) with (/ w * (Cexp (IRC t * w) * (IRC 1 * w)))%C
      by (change (IRC 1) with C1; field; exact Hw).
    exact HD.
  - intros t _. exact (RC_continuous_at_Cexp_lin w (fun u => u) t
      (derivable_continuous_pt _ _ (derivable_pt_id t))).
Qed.

(* A primitive of [t e^(tw)]: [e^(tw) (t / w - 1 / w^2)]. *)
Definition texpPrim (w : C) (t : R) : C :=
  (Cexp (IRC t * w) * (/ w * IRC t + - (/ w * / w)))%C.

Lemma texpPrim_0 (w : C) : texpPrim w 0 = (- (/ w * / w))%C.
Proof. unfold texpPrim. rewrite Cexp_IRC0. change (IRC 0) with C0. ring. Qed.

Lemma CRint_texp_lin (w : C) (a b : R) : w <> C0 -> a <= b ->
  CRint (fun t => IRC t * Cexp (IRC t * w))%C a b (texpPrim w b - texpPrim w a)%C.
Proof.
  intros Hw Hab. apply (CRint_derive (texpPrim w) (fun t => IRC t * Cexp (IRC t * w))%C a b Hab).
  - intros t _. unfold texpPrim. eapply RC_derivable_eq.
    + apply RC_derivable_mult.
      * exact (RC_derivable_Cexp_lin w (fun u => u) t 1 (derivable_pt_lim_id t)).
      * apply RC_derivable_plus; [| apply RC_derivable_const].
        apply RC_derivable_mult_l. exact (RC_derivable_IRC (fun u => u) t 1 (derivable_pt_lim_id t)).
    + cbv beta. change (IRC 1) with C1. field. exact Hw.
  - intros t _. apply RC_continuous_at_mult.
    + exact (RC_continuous_at_IRC (fun u => u) t (derivable_continuous_pt _ _ (derivable_pt_id t))).
    + exact (RC_continuous_at_Cexp_lin w (fun u => u) t
        (derivable_continuous_pt _ _ (derivable_pt_id t))).
Qed.

(* Integrals over [[-B, B]] computed on [(-B, 0)] and on [(0, B)]. *)
Lemma CRint_open_ext (f g : R -> C) (a b : R) (I : C) :
  a <= b -> (forall x, a < x < b -> g x = f x) -> CRint f a b I -> CRint g a b I.
Proof.
  intros Hab Heq [[H1] [H2]]. split; constructor.
  - apply (Rint_endpoints (fun t => Cre (f t)) _ a b _ Hab); [| exact H1].
    intros x Hx. cbv beta. rewrite (Heq x Hx). reflexivity.
  - apply (Rint_endpoints (fun t => Cim (f t)) _ a b _ Hab); [| exact H2].
    intros x Hx. cbv beta. rewrite (Heq x Hx). reflexivity.
Qed.

Lemma CRint_two_sided (F Fl Fr : R -> C) (B : R) (Il Ir : C) :
  0 <= B -> (forall xi, - B < xi < 0 -> F xi = Fl xi) ->
  (forall xi, 0 < xi < B -> F xi = Fr xi) ->
  CRint Fl (- B) 0 Il -> CRint Fr 0 B Ir -> CRint F (- B) B (Il + Ir)%C.
Proof.
  intros HB Hl Hr HIl HIr. apply (CRint_Chasles F (- B) 0 B).
  - exact (CRint_open_ext Fl F (- B) 0 Il ltac:(lra) Hl HIl).
  - exact (CRint_open_ext Fr F 0 B Ir HB Hr HIr).
Qed.

Lemma CRint_exp_two_sided (F : R -> C) (B : R) (alpha beta wl wr : C) :
  0 <= B -> wl <> C0 -> wr <> C0 ->
  (forall xi, - B < xi < 0 -> F xi = (alpha * Cexp (IRC xi * wl))%C) ->
  (forall xi, 0 < xi < B -> F xi = (beta * Cexp (IRC xi * wr))%C) ->
  CRint F (- B) B
    (alpha * ((C1 - Cexp (IRC (- B) * wl)) / wl) + beta * ((Cexp (IRC B * wr) - C1) / wr))%C.
Proof.
  intros HB Hwl Hwr Hl Hr.
  apply (CRint_two_sided F (fun xi => alpha * Cexp (IRC xi * wl))%C
    (fun xi => beta * Cexp (IRC xi * wr))%C B _ _ HB Hl Hr).
  - apply CRint_mult_l. rewrite <- (Cexp_IRC0 wl). apply CRint_exp_lin; [exact Hwl | lra].
  - apply CRint_mult_l. rewrite <- (Cexp_IRC0 wr). apply CRint_exp_lin; [exact Hwr | exact HB].
Qed.

Lemma CRint_texp_two_sided (F : R -> C) (B : R) (alpha beta wl wr : C) :
  0 <= B -> wl <> C0 -> wr <> C0 ->
  (forall xi, - B < xi < 0 -> F xi = (alpha * (IRC xi * Cexp (IRC xi * wl)))%C) ->
  (forall xi, 0 < xi < B -> F xi = (beta * (IRC xi * Cexp (IRC xi * wr)))%C) ->
  CRint F (- B) B
    (alpha * (texpPrim wl 0 - texpPrim wl (- B)) + beta * (texpPrim wr B - texpPrim wr 0))%C.
Proof.
  intros HB Hwl Hwr Hl Hr.
  apply (CRint_two_sided F (fun xi => alpha * (IRC xi * Cexp (IRC xi * wl)))%C
    (fun xi => beta * (IRC xi * Cexp (IRC xi * wr)))%C B _ _ HB Hl Hr).
  - apply CRint_mult_l. apply CRint_texp_lin; [exact Hwl | lra].
  - apply CRint_mult_l. apply CRint_texp_lin; [exact Hwr | exact HB].
Qed.

(** ** Truncations *)

(* [φ] on [[-B, B]], 0 outside. *)
Definition trunc (B : R) (phi : R -> C) (xi : R) : C :=
  if Rle_dec (Rabs xi) B then phi xi else C0.

Lemma trunc_in (B : R) (phi : R -> C) (xi : R) : Rabs xi <= B -> trunc B phi xi = phi xi.
Proof. intro H. unfold trunc. destruct (Rle_dec (Rabs xi) B); [reflexivity | contradiction]. Qed.

Lemma trunc_out (B : R) (phi : R -> C) (xi : R) : B < Rabs xi -> trunc B phi xi = C0.
Proof. intro H. unfold trunc. destruct (Rle_dec (Rabs xi) B); [lra | reflexivity]. Qed.

Local Lemma Rabs_le_bounds (x B : R) : Rabs x <= B -> - B <= x <= B.
Proof.
  intro H. pose proof (Rle_abs x). pose proof (Rle_abs (- x)) as H'. rewrite Rabs_Ropp in H'.
  lra.
Qed.

Lemma trunc_approximant (B : R) (phi : R -> C) :
  0 <= B -> (forall xi, RC_continuous_at phi xi) -> Approximant (trunc B phi) B.
Proof.
  intros HB Hphi. split; [| split].
  - intros xi Hxi. apply trunc_out. exact Hxi.
  - destruct (RC_bounded_on phi (- B) B ltac:(lra) (fun t _ => Hphi t)) as [M HM].
    exists (Rmax M 0). intro xi. unfold trunc. destruct (Rle_dec (Rabs xi) B) as [Hin | Hout].
    + eapply Rle_trans; [apply HM, Rabs_le_bounds, Hin | apply Rmax_l].
    + rewrite Cnorm_C0. apply Rmax_r.
  - intros a b.
    assert (Hre : Riemann_integrable (fun xi => Cre (phi xi)) (- B) B).
    { apply continuity_implies_RiemannInt; [lra |].
      intros xi _. apply RC_continuous_at_Cre. apply Hphi. }
    assert (Him : Riemann_integrable (fun xi => Cim (phi xi)) (- B) B).
    { apply continuity_implies_RiemannInt; [lra |].
      intros xi _. apply RC_continuous_at_Cim. apply Hphi. }
    split; constructor.
    + apply (Riemann_integrable_support _ B a b).
      * intros xi Hxi. rewrite (trunc_out B phi xi Hxi). reflexivity.
      * apply (Riemann_integrable_eq_compat (fun xi => Cre (phi xi))); [| exact Hre].
        intros xi Hxi. rewrite Rmin_left, Rmax_right in Hxi by lra.
        rewrite trunc_in; [reflexivity |]. apply Rabs_le. lra.
    + apply (Riemann_integrable_support _ B a b).
      * intros xi Hxi. rewrite (trunc_out B phi xi Hxi). reflexivity.
      * apply (Riemann_integrable_eq_compat (fun xi => Cim (phi xi))); [| exact Him].
        intros xi Hxi. rewrite Rmin_left, Rmax_right in Hxi by lra.
        rewrite trunc_in; [reflexivity |]. apply Rabs_le. lra.
Qed.

Local Lemma Rabs_minus_bound (x y M1 M2 : R) :
  Rabs x <= M1 -> Rabs y <= M2 -> Rabs (x + -1 * y) <= M1 + M2.
Proof.
  intros Hx Hy. replace (x + -1 * y) with (x + - y) by ring.
  eapply Rle_trans; [apply Rabs_triang |]. rewrite Rabs_Ropp. lra.
Qed.

Lemma RI_Cnorm_sqr_minus (g1 g2 : R -> C) (B1 B2 a b : R) :
  Approximant g1 B1 -> Approximant g2 B2 ->
  RI (fun xi => Cnorm_sqr (g1 xi - g2 xi)%C) a b.
Proof.
  intros [_ [[M1 HM1] H1]] [_ [[M2 HM2] H2]].
  destruct (H1 a b) as [[p1] [q1]]. destruct (H2 a b) as [[p2] [q2]]. constructor.
  pose proof (RiemannInt_P10 (-1) p1 p2) as pd1.
  pose proof (RiemannInt_P10 (-1) q1 q2) as pd2.
  assert (Bd1 : forall t, Rabs (Cre (g1 t) + -1 * Cre (g2 t)) <= M1 + M2).
  { intro t. apply Rabs_minus_bound; (eapply Rle_trans; [apply Cre_le_Cnorm |]);
      [apply HM1 | apply HM2]. }
  assert (Bd2 : forall t, Rabs (Cim (g1 t) + -1 * Cim (g2 t)) <= M1 + M2).
  { intro t. apply Rabs_minus_bound; (eapply Rle_trans; [apply Cim_le_Cnorm |]);
      [apply HM1 | apply HM2]. }
  apply (Riemann_integrable_eq_compat (fun t =>
    (Cre (g1 t) + -1 * Cre (g2 t)) * (Cre (g1 t) + -1 * Cre (g2 t)) +
    (Cim (g1 t) + -1 * Cim (g2 t)) * (Cim (g1 t) + -1 * Cim (g2 t)))).
  - intros t _. unfold Cnorm_sqr. destruct (g1 t) as [u1 v1], (g2 t) as [u2 v2]. simpl. ring.
  - apply Riemann_integrable_plus.
    + exact (Riemann_integrable_mult _ _ a b (M1 + M2) (M1 + M2)
        (fun t _ => Bd1 t) (fun t _ => Bd1 t) pd1 pd1).
    + exact (Riemann_integrable_mult _ _ a b (M1 + M2) (M1 + M2)
        (fun t _ => Bd2 t) (fun t _ => Bd2 t) pd2 pd2).
Qed.

(* The truncations of [φ] to growing windows [[-B n, B n]] form a rapidly Cauchy sequence when
   [|φ|^2 <= bnd n] between [B n] and [B (n + 1)], with [bnd n * 2 B (n + 1) <= K 4^(-n)]. *)
Lemma trunc_cauchy (phi : R -> C) (B bnd : nat -> R) (K : R) :
  (forall xi, RC_continuous_at phi xi) -> (forall n, 0 <= B n) ->
  (forall n, B n <= B (S n)) -> (forall n, 0 <= bnd n) ->
  (forall n xi, B n < Rabs xi <= B (S n) -> Cnorm_sqr (phi xi) <= bnd n) ->
  (forall n, bnd n * (2 * B (S n)) <= K * (/ 4) ^ n) ->
  exists K', forall n, exists I,
    inhabited (Rint (fun xi => Cnorm_sqr (trunc (B (S n)) phi xi - trunc (B n) phi xi)%C)
      (- Rmax (B n) (B (S n))) (Rmax (B n) (B (S n))) I) /\ I <= K' * (/ 4) ^ n.
Proof.
  intros Hphi HB0 HBS Hbnd0 Hbnd HK. exists K. intro n.
  rewrite Rmax_right by apply HBS.
  destruct (RI_Cnorm_sqr_minus (trunc (B (S n)) phi) (trunc (B n) phi) (B (S n)) (B n)
    (- B (S n)) (B (S n)) (trunc_approximant _ phi (HB0 (S n)) Hphi)
    (trunc_approximant _ phi (HB0 n) Hphi)) as [pr].
  exists (RiemannInt pr). split.
  - constructor. exists pr. reflexivity.
  - eapply Rle_trans; [| apply (HK n)].
    replace (bnd n * (2 * B (S n))) with (bnd n * (B (S n) - - B (S n))) by ring.
    apply (Rint_le_compat
      (fun xi => Cnorm_sqr (trunc (B (S n)) phi xi - trunc (B n) phi xi)%C) (fct_cte (bnd n))
      (- B (S n)) (B (S n))).
    + pose proof (HB0 (S n)). lra.
    + intros u Hu. unfold fct_cte.
      assert (Hu' : Rabs u <= B (S n)) by (apply Rabs_le; lra).
      rewrite (trunc_in _ phi u Hu').
      destruct (Rle_dec (Rabs u) (B n)) as [Hn | Hn].
      * rewrite (trunc_in _ phi u Hn). replace (phi u - phi u)%C with C0 by ring.
        unfold Cnorm_sqr. simpl. pose proof (Hbnd0 n). lra.
      * rewrite (trunc_out (B n) phi u ltac:(lra)). replace (phi u - C0)%C with (phi u) by ring.
        apply Hbnd. lra.
    + exists pr. reflexivity.
    + apply Rint_constant.
Qed.

(** ** Numerical bounds *)

Lemma exp_neg_2PI_le : exp (- (2 * PI)) <= / 16.
Proof.
  pose proof PI2_3_2 as Hpi.
  assert (H1 : 4 < exp PI) by (pose proof (exp_ineq1_le PI); lra).
  assert (H2 : 16 < exp (2 * PI)).
  { replace (2 * PI) with (PI + PI) by ring. rewrite exp_plus. nra. }
  rewrite exp_Ropp. apply Rinv_le_contravar; lra.
Qed.

(* [e^(-2πn)]. *)
Definition expDecay (n : nat) : R := exp (- (2 * PI * INR n)).

Lemma expDecay_pos (n : nat) : 0 < expDecay n.
Proof. apply exp_pos. Qed.

Lemma expDecay_le (n : nat) : expDecay n <= (/ 16) ^ n.
Proof.
  unfold expDecay. induction n as [| n IH].
  - change (INR 0) with 0. rewrite Rmult_0_r, Ropp_0, exp_0. simpl. lra.
  - rewrite S_INR.
    replace (- (2 * PI * (INR n + 1))) with (- (2 * PI * INR n) + - (2 * PI)) by ring.
    rewrite exp_plus. change ((/ 16) ^ S n) with (/ 16 * (/ 16) ^ n).
    replace (/ 16 * (/ 16) ^ n) with ((/ 16) ^ n * / 16) by ring.
    apply Rmult_le_compat; [left; apply exp_pos | left; apply exp_pos | exact IH |].
    apply exp_neg_2PI_le.
Qed.

Lemma INR_S_le_pow2 (n : nat) : INR (S n) <= 2 ^ n.
Proof.
  induction n as [| n IH].
  - simpl. lra.
  - rewrite S_INR. change (2 ^ S n) with (2 * 2 ^ n).
    assert (1 <= 2 ^ n) by (apply pow_R1_Rle; lra). lra.
Qed.

Lemma decay_bound_lin (n : nat) : INR n * expDecay n <= (/ 8) ^ n.
Proof.
  pose proof (expDecay_pos n). pose proof (expDecay_le n). pose proof (INR_S_le_pow2 n).
  pose proof (pos_INR n). assert (INR n <= INR (S n)) by (apply le_INR; lia).
  apply Rle_trans with (2 ^ n * (/ 16) ^ n).
  - apply Rmult_le_compat; lra.
  - rewrite <- Rpow_mult_distr. apply pow_incr. lra.
Qed.

Lemma decay_bound1 (n : nat) : INR (S n) * (expDecay n * expDecay n) <= (/ 4) ^ n.
Proof.
  pose proof (expDecay_pos n). pose proof (expDecay_le n). pose proof (INR_S_le_pow2 n).
  pose proof (pos_INR (S n)).
  apply Rle_trans with (2 ^ n * ((/ 16) ^ n * (/ 16) ^ n)).
  - apply Rmult_le_compat; [lra | nra | lra |]. apply Rmult_le_compat; lra.
  - rewrite <- !Rpow_mult_distr. apply pow_incr. lra.
Qed.

Lemma decay_bound3 (n : nat) :
  INR (S n) * INR (S n) * INR (S n) * (expDecay n * expDecay n) <= (/ 4) ^ n.
Proof.
  pose proof (expDecay_pos n). pose proof (expDecay_le n). pose proof (INR_S_le_pow2 n).
  pose proof (pos_INR (S n)).
  apply Rle_trans with (2 ^ n * 2 ^ n * 2 ^ n * ((/ 16) ^ n * (/ 16) ^ n)).
  - apply Rmult_le_compat; [nra | nra | | apply Rmult_le_compat; lra].
    apply Rmult_le_compat; [nra | lra | | lra]. apply Rmult_le_compat; lra.
  - rewrite <- !Rpow_mult_distr. apply pow_incr. lra.
Qed.

(** ** Limits *)

Lemma Cseq_cv_0_of_bound (u : nat -> C) (M q : R) :
  0 <= q < 1 -> (forall n, Cnorm (u n) <= M * q ^ n) -> Cseq_cv u C0.
Proof.
  intros [Hq0 Hq1] Hu e He.
  set (M' := Rabs M + 1).
  assert (HM' : 0 < M') by (unfold M'; pose proof (Rabs_pos M); lra).
  destruct (pow_lt_1_zero q ltac:(rewrite Rabs_pos_eq; lra) (e / M')
    ltac:(apply Rdiv_lt_0_compat; lra)) as [N HN].
  exists N. intros n Hn.
  replace (u n - C0)%C with (u n) by ring.
  specialize (HN n Hn). rewrite Rabs_pos_eq in HN by (apply pow_le; lra).
  eapply Rle_lt_trans; [apply Hu |].
  apply Rle_lt_trans with (M' * q ^ n).
  - apply Rmult_le_compat_r; [apply pow_le; lra |]. unfold M'. pose proof (Rle_abs M). lra.
  - replace e with (M' * (e / M')) by (field; lra). apply Rmult_lt_compat_l; assumption.
Qed.

Lemma Cseq_cv_add_scal_0 (a u : nat -> C) (A P : C) :
  Cseq_cv a A -> Cseq_cv u C0 -> Cseq_cv (fun n => a n + P * u n)%C A.
Proof.
  intros Ha Hu.
  pose proof (Cseq_cv_add_compat a (fun n => (P * u n)%C) A (P * C0)%C Ha
    (Cseq_cv_mult_compat (fun _ => P) u P C0 (Cseq_cst_cv P) Hu)) as H.
  replace (A + P * C0)%C with A in H by ring. exact H.
Qed.

Lemma l2coe_of_cv (f : ComplexL2) (x : R) (L : C) :
  Cseq_cv (fun n => fourierInvApprox (l2_seq f n) (l2_bound f n) x) L -> l2coe f x = L.
Proof.
  intro H. unfold l2coe. apply C_iota_spec; [exact H |].
  intros L' HL'. exact (Cseq_cv_unique _ L' L HL' H).
Qed.

Lemma null_empty (N : R -> Prop) : (forall x, ~ N x) -> null N.
Proof.
  intros HN e He. exists (fun _ => 0), (fun _ => 0). split; [| split].
  - intro k. apply Rle_refl.
  - intros x Hx. exfalso. exact (HN x Hx).
  - intro n. rewrite sum_eq_R0; [lra |]. intros k _. ring.
Qed.

(* The limits of the two closed forms when the windows grow and the boundary terms vanish. *)
Lemma cv_exp_two_sided (Bn : nat -> R) (wl wr alpha beta : C) :
  Cseq_cv (fun n => Cexp (IRC (- Bn n) * wl)) C0 -> Cseq_cv (fun n => Cexp (IRC (Bn n) * wr)) C0 ->
  Cseq_cv (fun n => alpha * ((C1 - Cexp (IRC (- Bn n) * wl)) / wl) +
    beta * ((Cexp (IRC (Bn n) * wr) - C1) / wr))%C (alpha / wl - beta / wr)%C.
Proof.
  intros H1 H2.
  apply (Cseq_cv_eq_compat (fun n => (alpha / wl - beta / wr) +
    (- (alpha / wl)) * Cexp (IRC (- Bn n) * wl) + (beta / wr) * Cexp (IRC (Bn n) * wr))%C).
  - intro n. cbv beta. unfold Cdiv. ring.
  - apply Cseq_cv_add_scal_0; [| exact H2]. apply Cseq_cv_add_scal_0; [| exact H1].
    apply Cseq_cst_cv.
Qed.

Lemma cv_texp_two_sided (Bn : nat -> R) (wl wr alpha beta : C) :
  Cseq_cv (fun n => Cexp (IRC (- Bn n) * wl)) C0 -> Cseq_cv (fun n => Cexp (IRC (Bn n) * wr)) C0 ->
  Cseq_cv (fun n => IRC (Bn n) * Cexp (IRC (- Bn n) * wl))%C C0 ->
  Cseq_cv (fun n => IRC (Bn n) * Cexp (IRC (Bn n) * wr))%C C0 ->
  Cseq_cv (fun n => alpha * (texpPrim wl 0 - texpPrim wl (- Bn n)) +
    beta * (texpPrim wr (Bn n) - texpPrim wr 0))%C
    (alpha * - (/ wl * / wl) + beta * (/ wr * / wr))%C.
Proof.
  intros H1 H2 H3 H4.
  apply (Cseq_cv_eq_compat (fun n => (alpha * - (/ wl * / wl) + beta * (/ wr * / wr)) +
    (alpha * (/ wl * / wl)) * Cexp (IRC (- Bn n) * wl) +
    (alpha * / wl) * (IRC (Bn n) * Cexp (IRC (- Bn n) * wl)) +
    (- (beta * (/ wr * / wr))) * Cexp (IRC (Bn n) * wr) +
    (beta * / wr) * (IRC (Bn n) * Cexp (IRC (Bn n) * wr)))%C).
  - intro n. cbv beta. rewrite !texpPrim_0. unfold texpPrim. rewrite IRC_opp. ring.
  - apply Cseq_cv_add_scal_0; [| exact H4]. apply Cseq_cv_add_scal_0; [| exact H2].
    apply Cseq_cv_add_scal_0; [| exact H3]. apply Cseq_cv_add_scal_0; [| exact H1].
    apply Cseq_cst_cv.
Qed.

(** ** Truncated Fourier transforms as elements of [ComplexL2] *)

Definition TruncCauchy (phi : R -> C) (B : nat -> R) : Prop :=
  exists K, forall n, exists I,
    inhabited (Rint (fun xi => Cnorm_sqr (trunc (B (S n)) phi xi - trunc (B n) phi xi)%C)
      (- Rmax (B n) (B (S n))) (Rmax (B n) (B (S n))) I) /\ I <= K * (/ 4) ^ n.

Lemma truncCauchy_of_bound (phi : R -> C) (B bnd : nat -> R) (K : R) :
  (forall xi, RC_continuous_at phi xi) -> (forall n, 0 <= B n) ->
  (forall n, B n <= B (S n)) -> (forall n, 0 <= bnd n) ->
  (forall n xi, B n < Rabs xi <= B (S n) -> Cnorm_sqr (phi xi) <= bnd n) ->
  (forall n, bnd n * (2 * B (S n)) <= K * (/ 4) ^ n) -> TruncCauchy phi B.
Proof. exact (trunc_cauchy phi B bnd K). Qed.

(* The element of complex L^2 whose Fourier transform is [φ]: its approximants are the
   truncations of [φ] to [[-B n, B n]]. *)
Definition truncL2 (phi : R -> C) (B : nat -> R) (HB : forall n, 0 <= B n)
  (Hphi : forall xi, RC_continuous_at phi xi) (Hc : TruncCauchy phi B) : ComplexL2 :=
  mkComplexL2 (fun n => trunc (B n) phi) B (fun n => trunc_approximant (B n) phi (HB n) Hphi) Hc.

(** ** The windows [[-n/ε, n/ε]] *)

Definition poissonBound (eps : R) (n : nat) : R := INR n / eps.

Lemma poissonBound_nonneg (eps : R) (n : nat) : 0 < eps -> 0 <= poissonBound eps n.
Proof.
  intro He. unfold poissonBound, Rdiv.
  apply Rmult_le_pos; [apply pos_INR | left; apply Rinv_0_lt_compat; exact He].
Qed.

Lemma poissonBound_le_S (eps : R) (n : nat) :
  0 < eps -> poissonBound eps n <= poissonBound eps (S n).
Proof.
  intro He. unfold poissonBound, Rdiv.
  apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; exact He |]. apply le_INR. lia.
Qed.

(* [e^(-2πε|ξ|) <= e^(-2πn)] for [|ξ| > n/ε]. *)
Lemma exp_abs_le_decay (eps xi : R) (n : nat) :
  0 < eps -> poissonBound eps n < Rabs xi -> exp (- (2 * PI * eps) * Rabs xi) <= expDecay n.
Proof.
  intros He H. unfold expDecay. apply exp_le_compat. pose proof PI_RGT_0.
  unfold poissonBound in H.
  replace (- (2 * PI * INR n)) with (- (2 * PI * eps) * (INR n / eps)) by (field; lra).
  assert (Hc : 0 < 2 * PI * eps) by nra.
  apply Rmult_le_compat_neg_l; lra.
Qed.

Local Lemma continuity_pt_exp_abs (k xi : R) : continuity_pt (fun u => exp (k * Rabs u)) xi.
Proof.
  change (continuity_pt (comp exp (mult_real_fct k Rabs)) xi).
  apply continuity_pt_comp.
  - apply continuity_pt_scal. apply Rcontinuity_abs.
  - apply derivable_continuous_pt. apply derivable_pt_exp.
Qed.

Local Lemma Cnorm_sqr_IRC (r : R) : Cnorm_sqr (IRC r) = r * r.
Proof. unfold Cnorm_sqr, IRC, R_R_to_C. simpl. ring. Qed.

Local Lemma Cnorm_sqr_Ci_IRC (r : R) : Cnorm_sqr (Ci * IRC r)%C = r * r.
Proof. unfold Cnorm_sqr, Ci, IRC, R_R_to_C. simpl. ring. Qed.

(* The exponents on the two half-lines: [e(ξx) e^(-2πε|ξ|) = exp(ξ w)] with
   [w = 2πε + 2πix] for [ξ < 0] and [w = -2πε + 2πix] for [ξ > 0]. *)
Definition wLeft (eps x : R) : C := R_R_to_C (2 * PI * eps) (2 * PI * x).
Definition wRight (eps x : R) : C := R_R_to_C (- (2 * PI * eps)) (2 * PI * x).

Lemma wLeft_neq0 (eps x : R) : 0 < eps -> wLeft eps x <> C0.
Proof.
  intros He H. pose proof PI_RGT_0. apply (f_equal Cre) in H.
  unfold wLeft, R_R_to_C, C0 in H. simpl in H. nra.
Qed.

Lemma wRight_neq0 (eps x : R) : 0 < eps -> wRight eps x <> C0.
Proof.
  intros He H. pose proof PI_RGT_0. apply (f_equal Cre) in H.
  unfold wRight, R_R_to_C, C0 in H. simpl in H. nra.
Qed.

Lemma expi_exp_abs_neg (eps x xi : R) : xi < 0 ->
  (expi (xi * x) * IRC (exp (- (2 * PI * eps) * Rabs xi)))%C = Cexp (IRC xi * wLeft eps x).
Proof.
  intro H. rewrite Rabs_left by exact H.
  replace (- (2 * PI * eps) * - xi) with (2 * PI * eps * xi) by ring.
  unfold wLeft. apply expi_mul_exp.
Qed.

Lemma expi_exp_abs_pos (eps x xi : R) : 0 < xi ->
  (expi (xi * x) * IRC (exp (- (2 * PI * eps) * Rabs xi)))%C = Cexp (IRC xi * wRight eps x).
Proof. intro H. rewrite Rabs_pos_eq by lra. unfold wRight. apply expi_mul_exp. Qed.

Lemma integrand_neg (eps x xi : R) (alpha g : C) : xi < 0 ->
  g = (alpha * IRC (exp (- (2 * PI * eps) * Rabs xi)))%C ->
  (expi (xi * x) * g)%C = (alpha * Cexp (IRC xi * wLeft eps x))%C.
Proof. intros H ->. rewrite <- (expi_exp_abs_neg eps x xi H). ring. Qed.

Lemma integrand_pos (eps x xi : R) (alpha g : C) : 0 < xi ->
  g = (alpha * IRC (exp (- (2 * PI * eps) * Rabs xi)))%C ->
  (expi (xi * x) * g)%C = (alpha * Cexp (IRC xi * wRight eps x))%C.
Proof. intros H ->. rewrite <- (expi_exp_abs_pos eps x xi H). ring. Qed.

Lemma integrand_t_neg (eps x xi : R) (alpha g : C) : xi < 0 ->
  g = (alpha * (IRC xi * IRC (exp (- (2 * PI * eps) * Rabs xi))))%C ->
  (expi (xi * x) * g)%C = (alpha * (IRC xi * Cexp (IRC xi * wLeft eps x)))%C.
Proof. intros H ->. rewrite <- (expi_exp_abs_neg eps x xi H). ring. Qed.

Lemma integrand_t_pos (eps x xi : R) (alpha g : C) : 0 < xi ->
  g = (alpha * (IRC xi * IRC (exp (- (2 * PI * eps) * Rabs xi))))%C ->
  (expi (xi * x) * g)%C = (alpha * (IRC xi * Cexp (IRC xi * wRight eps x)))%C.
Proof. intros H ->. rewrite <- (expi_exp_abs_pos eps x xi H). ring. Qed.

Lemma Cnorm_el (eps x : R) (n : nat) : 0 < eps ->
  Cnorm (Cexp (IRC (- poissonBound eps n) * wLeft eps x)) = expDecay n.
Proof.
  intro He. rewrite Cnorm_Cexp. unfold expDecay. f_equal.
  unfold poissonBound, wLeft, IRC, R_R_to_C. simpl. field. lra.
Qed.

Lemma Cnorm_er (eps x : R) (n : nat) : 0 < eps ->
  Cnorm (Cexp (IRC (poissonBound eps n) * wRight eps x)) = expDecay n.
Proof.
  intro He. rewrite Cnorm_Cexp. unfold expDecay. f_equal.
  unfold poissonBound, wRight, IRC, R_R_to_C. simpl. field. lra.
Qed.

Lemma el_cv (eps x : R) : 0 < eps ->
  Cseq_cv (fun n => Cexp (IRC (- poissonBound eps n) * wLeft eps x)) C0.
Proof.
  intro He. apply (Cseq_cv_0_of_bound _ 1 (/ 16)); [lra |].
  intro n. rewrite (Cnorm_el eps x n He), Rmult_1_l. apply expDecay_le.
Qed.

Lemma er_cv (eps x : R) : 0 < eps ->
  Cseq_cv (fun n => Cexp (IRC (poissonBound eps n) * wRight eps x)) C0.
Proof.
  intro He. apply (Cseq_cv_0_of_bound _ 1 (/ 16)); [lra |].
  intro n. rewrite (Cnorm_er eps x n He), Rmult_1_l. apply expDecay_le.
Qed.

Local Lemma bound_decay_le (eps : R) (n : nat) : 0 < eps ->
  Rabs (poissonBound eps n) * expDecay n <= / eps * (/ 8) ^ n.
Proof.
  intro He. rewrite Rabs_pos_eq by (apply poissonBound_nonneg; exact He).
  unfold poissonBound.
  replace (INR n / eps * expDecay n) with (/ eps * (INR n * expDecay n)) by (field; lra).
  apply Rmult_le_compat_l; [left; apply Rinv_0_lt_compat; exact He | apply decay_bound_lin].
Qed.

Lemma Bel_cv (eps x : R) : 0 < eps ->
  Cseq_cv (fun n => IRC (poissonBound eps n) * Cexp (IRC (- poissonBound eps n) * wLeft eps x))%C C0.
Proof.
  intro He. apply (Cseq_cv_0_of_bound _ (/ eps) (/ 8)); [lra |].
  intro n. rewrite Cnorm_Cmult, Cnorm_IRC_Rabs, (Cnorm_el eps x n He).
  apply bound_decay_le. exact He.
Qed.

Lemma Ber_cv (eps x : R) : 0 < eps ->
  Cseq_cv (fun n => IRC (poissonBound eps n) * Cexp (IRC (poissonBound eps n) * wRight eps x))%C C0.
Proof.
  intro He. apply (Cseq_cv_0_of_bound _ (/ eps) (/ 8)); [lra |].
  intro n. rewrite Cnorm_Cmult, Cnorm_IRC_Rabs, (Cnorm_er eps x n He).
  apply bound_decay_le. exact He.
Qed.

(* The inverse Fourier integrals over the windows [[-n/ε, n/ε]] of functions equal to
   [α e^(-2πε|ξ|)] (or to [α ξ e^(-2πε|ξ|)]) on [ξ < 0] and to [β e^(-2πε|ξ|)] (or
   [β ξ e^(-2πε|ξ|)]) on [ξ > 0]. *)
Lemma fourierInv_cv_exp (g : nat -> R -> C) (eps x : R) (alpha beta : C) : 0 < eps ->
  (forall n xi, - poissonBound eps n < xi < 0 ->
    (expi (xi * x) * g n xi)%C = (alpha * Cexp (IRC xi * wLeft eps x))%C) ->
  (forall n xi, 0 < xi < poissonBound eps n ->
    (expi (xi * x) * g n xi)%C = (beta * Cexp (IRC xi * wRight eps x))%C) ->
  Cseq_cv (fun n => fourierInvApprox (g n) (poissonBound eps n) x)
    (alpha / wLeft eps x - beta / wRight eps x)%C.
Proof.
  intros He Hl Hr.
  apply (Cseq_cv_eq_compat (fun n =>
    alpha * ((C1 - Cexp (IRC (- poissonBound eps n) * wLeft eps x)) / wLeft eps x) +
    beta * ((Cexp (IRC (poissonBound eps n) * wRight eps x) - C1) / wRight eps x))%C).
  - intro n. cbv beta. symmetry. unfold fourierInvApprox. apply CInt_spec.
    apply CRint_exp_two_sided.
    + apply poissonBound_nonneg. exact He.
    + apply wLeft_neq0. exact He.
    + apply wRight_neq0. exact He.
    + intros xi Hxi. apply Hl. exact Hxi.
    + intros xi Hxi. apply Hr. exact Hxi.
  - apply cv_exp_two_sided; [apply el_cv | apply er_cv]; exact He.
Qed.

Lemma fourierInv_cv_texp (g : nat -> R -> C) (eps x : R) (alpha beta : C) : 0 < eps ->
  (forall n xi, - poissonBound eps n < xi < 0 ->
    (expi (xi * x) * g n xi)%C = (alpha * (IRC xi * Cexp (IRC xi * wLeft eps x)))%C) ->
  (forall n xi, 0 < xi < poissonBound eps n ->
    (expi (xi * x) * g n xi)%C = (beta * (IRC xi * Cexp (IRC xi * wRight eps x)))%C) ->
  Cseq_cv (fun n => fourierInvApprox (g n) (poissonBound eps n) x)
    (alpha * - (/ wLeft eps x * / wLeft eps x) + beta * (/ wRight eps x * / wRight eps x))%C.
Proof.
  intros He Hl Hr.
  apply (Cseq_cv_eq_compat (fun n =>
    alpha * (texpPrim (wLeft eps x) 0 - texpPrim (wLeft eps x) (- poissonBound eps n)) +
    beta * (texpPrim (wRight eps x) (poissonBound eps n) - texpPrim (wRight eps x) 0))%C).
  - intro n. cbv beta. symmetry. unfold fourierInvApprox. apply CInt_spec.
    apply CRint_texp_two_sided.
    + apply poissonBound_nonneg. exact He.
    + apply wLeft_neq0. exact He.
    + apply wRight_neq0. exact He.
    + intros xi Hxi. apply Hl. exact Hxi.
    + intros xi Hxi. apply Hr. exact Hxi.
  - apply cv_texp_two_sided; [apply el_cv | apply er_cv | apply Bel_cv | apply Ber_cv]; exact He.
Qed.

(** ** The Poisson kernel *)

(* [𝓕 (ε / (ε^2 + x^2)) (ξ) = π e^(-2πε|ξ|)]. *)
Definition poissonPhi (eps xi : R) : C := IRC (PI * exp (- (2 * PI * eps) * Rabs xi)).

Lemma poissonPhi_continuous (eps : R) : forall xi, RC_continuous_at (poissonPhi eps) xi.
Proof.
  intro xi. unfold poissonPhi.
  apply (RC_continuous_at_IRC (fun u => PI * exp (- (2 * PI * eps) * Rabs u))).
  change (continuity_pt (mult_real_fct PI (fun u => exp (- (2 * PI * eps) * Rabs u))) xi).
  apply continuity_pt_scal. apply continuity_pt_exp_abs.
Qed.

Lemma poisson_truncCauchy (eps : R) : 0 < eps -> TruncCauchy (poissonPhi eps) (poissonBound eps).
Proof.
  intro He. pose proof PI_RGT_0 as Hp.
  apply (truncCauchy_of_bound (poissonPhi eps) (poissonBound eps)
    (fun n => PI * PI * (expDecay n * expDecay n)) (2 * PI * PI / eps)).
  - apply poissonPhi_continuous.
  - intro n. apply poissonBound_nonneg. exact He.
  - intro n. apply poissonBound_le_S. exact He.
  - intro n. pose proof (expDecay_pos n). cbv beta.
    apply Rmult_le_pos; [nra | nra].
  - intros n xi [H _]. cbv beta. unfold poissonPhi. rewrite Cnorm_sqr_IRC.
    pose proof (exp_abs_le_decay eps xi n He H) as Hd.
    pose proof (exp_pos (- (2 * PI * eps) * Rabs xi)) as He0.
    set (e := exp (- (2 * PI * eps) * Rabs xi)) in *.
    replace (PI * e * (PI * e)) with (PI * PI * (e * e)) by ring.
    apply Rmult_le_compat_l; [nra |]. apply Rmult_le_compat; lra.
  - intro n. cbv beta. unfold poissonBound.
    replace (PI * PI * (expDecay n * expDecay n) * (2 * (INR (S n) / eps)))
      with (2 * PI * PI / eps * (INR (S n) * (expDecay n * expDecay n))) by (field; lra).
    apply Rmult_le_compat_l; [| apply decay_bound1].
    unfold Rdiv. apply Rmult_le_pos; [nra | left; apply Rinv_0_lt_compat; exact He].
Qed.

Definition poissonL2 (eps : R) (He : 0 < eps) : ComplexL2 :=
  truncL2 (poissonPhi eps) (poissonBound eps) (fun n => poissonBound_nonneg eps n He)
    (poissonPhi_continuous eps) (poisson_truncCauchy eps He).

Lemma poisson_limit (eps x : R) : 0 < eps ->
  (IRC PI / wLeft eps x - IRC PI / wRight eps x)%C = IRC (eps / (eps ^ 2 + x ^ 2)).
Proof.
  intro He. pose proof PI_RGT_0 as Hp.
  assert (Hq : 0 < eps * eps + x * x) by nra.
  assert (Hd : 0 < PI * PI * (eps * eps + x * x)) by (apply Rmult_lt_0_compat; nra).
  unfold wLeft, wRight, Cdiv, IRC, R_R_to_C.
  apply injective_projections; simpl; field; repeat split; nra.
Qed.

Lemma poisson_hilbert_limit (eps x : R) : 0 < eps ->
  (Ci * IRC PI / wLeft eps x - - Ci * IRC PI / wRight eps x)%C = IRC (x / (eps ^ 2 + x ^ 2)).
Proof.
  intro He. pose proof PI_RGT_0 as Hp.
  assert (Hq : 0 < eps * eps + x * x) by nra.
  assert (Hd : 0 < PI * PI * (eps * eps + x * x)) by (apply Rmult_lt_0_compat; nra).
  unfold wLeft, wRight, Cdiv, Ci, IRC, R_R_to_C.
  apply injective_projections; simpl; field; repeat split; nra.
Qed.

Lemma poisson_cv (eps x : R) (He : 0 < eps) :
  Cseq_cv (fun n => fourierInvApprox (trunc (poissonBound eps n) (poissonPhi eps))
    (poissonBound eps n) x) (IRC (eps / (eps ^ 2 + x ^ 2))).
Proof.
  rewrite <- (poisson_limit eps x He).
  apply (fourierInv_cv_exp (fun n => trunc (poissonBound eps n) (poissonPhi eps)) eps x
    (IRC PI) (IRC PI) He).
  - intros n xi Hxi. cbv beta. rewrite trunc_in by (apply Rabs_le; lra).
    apply integrand_neg; [lra |]. unfold poissonPhi. apply IRC_mult.
  - intros n xi Hxi. cbv beta. rewrite trunc_in by (apply Rabs_le; lra).
    apply integrand_pos; [lra |]. unfold poissonPhi. apply IRC_mult.
Qed.

Lemma poisson_hilbert_cv (eps x : R) (He : 0 < eps) :
  Cseq_cv (fun n => fourierInvApprox
    (fun xi => hilbertSymbol xi * trunc (poissonBound eps n) (poissonPhi eps) xi)%C
    (poissonBound eps n) x) (IRC (x / (eps ^ 2 + x ^ 2))).
Proof.
  rewrite <- (poisson_hilbert_limit eps x He).
  apply (fourierInv_cv_exp
    (fun n xi => hilbertSymbol xi * trunc (poissonBound eps n) (poissonPhi eps) xi)%C eps x
    (Ci * IRC PI)%C (- Ci * IRC PI)%C He).
  - intros n xi Hxi. cbv beta. rewrite trunc_in by (apply Rabs_le; lra).
    rewrite (hilbertSymbol_of_neg xi) by lra.
    apply integrand_neg; [lra |]. unfold poissonPhi. rewrite IRC_mult. ring.
  - intros n xi Hxi. cbv beta. rewrite trunc_in by (apply Rabs_le; lra).
    rewrite (hilbertSymbol_of_pos xi) by lra.
    apply integrand_pos; [lra |]. unfold poissonPhi. rewrite IRC_mult. ring.
Qed.

(* PDE.Analysis.isHilbertPair_poisson *)
Theorem isHilbertPair_poisson (eps : R) : 0 < eps ->
  IsHilbertPair (fun x => eps / (eps ^ 2 + x ^ 2)) (fun x => x / (eps ^ 2 + x ^ 2)).
Proof.
  intro He. exists (poissonL2 eps He).
  split; apply null_empty; intros x Hx; apply Hx; symmetry; apply l2coe_of_cv.
  - exact (poisson_cv eps x He).
  - exact (poisson_hilbert_cv eps x He).
Qed.

(** ** The x-derivative of the Poisson kernel *)

(* [𝓕 (-(2εx) / (ε^2 + x^2)^2) (ξ) = 2πiξ π e^(-2πε|ξ|)]. *)
Definition derivPhi (eps xi : R) : C :=
  (Ci * IRC (2 * PI ^ 2 * xi * exp (- (2 * PI * eps) * Rabs xi)))%C.

Lemma derivPhi_continuous (eps : R) : forall xi, RC_continuous_at (derivPhi eps) xi.
Proof.
  intro xi. unfold derivPhi.
  apply (RC_continuous_at_mult (fun _ => Ci)
    (fun u => IRC (2 * PI ^ 2 * u * exp (- (2 * PI * eps) * Rabs u)))).
  - apply RC_continuous_at_const.
  - apply (RC_continuous_at_IRC (fun u => 2 * PI ^ 2 * u * exp (- (2 * PI * eps) * Rabs u))).
    change (continuity_pt (mult_fct (mult_real_fct (2 * PI ^ 2) id)
      (fun u => exp (- (2 * PI * eps) * Rabs u))) xi).
    apply continuity_pt_mult; [| apply continuity_pt_exp_abs].
    apply continuity_pt_scal. apply derivable_continuous_pt. apply derivable_pt_id.
Qed.

Lemma derivPhi_eq (eps xi : R) :
  derivPhi eps xi = (Ci * IRC (2 * PI ^ 2) * (IRC xi * IRC (exp (- (2 * PI * eps) * Rabs xi))))%C.
Proof. unfold derivPhi. rewrite !IRC_mult. ring. Qed.

Lemma deriv_truncCauchy (eps : R) : 0 < eps -> TruncCauchy (derivPhi eps) (poissonBound eps).
Proof.
  intro He. pose proof PI_RGT_0 as Hp. pose proof (pow_lt PI 2 Hp) as Hp2.
  apply (truncCauchy_of_bound (derivPhi eps) (poissonBound eps)
    (fun n => (2 * PI ^ 2 * poissonBound eps (S n) * expDecay n) *
      (2 * PI ^ 2 * poissonBound eps (S n) * expDecay n)) (8 * PI ^ 4 / (eps * eps * eps))).
  - apply derivPhi_continuous.
  - intro n. apply poissonBound_nonneg. exact He.
  - intro n. apply poissonBound_le_S. exact He.
  - intro n. cbv beta. apply Rle_0_sqr.
  - intros n xi [H1 H2]. cbv beta. unfold derivPhi. rewrite Cnorm_sqr_Ci_IRC.
    pose proof (exp_abs_le_decay eps xi n He H1) as Hd.
    pose proof (exp_pos (- (2 * PI * eps) * Rabs xi)) as He0.
    pose proof (expDecay_pos n) as HE.
    set (e := exp (- (2 * PI * eps) * Rabs xi)) in *.
    assert (Hxx : Rabs xi * Rabs xi = xi * xi) by (unfold Rabs; destruct (Rcase_abs xi); ring).
    replace (2 * PI ^ 2 * xi * e * (2 * PI ^ 2 * xi * e))
      with ((2 * PI ^ 2 * Rabs xi * e) * (2 * PI ^ 2 * Rabs xi * e))
      by (transitivity ((2 * PI ^ 2) * (2 * PI ^ 2) * (Rabs xi * Rabs xi) * (e * e)); [ring |];
          rewrite Hxx; ring).
    pose proof (Rabs_pos xi) as Ha.
    assert (Hm0 : 0 <= 2 * PI ^ 2 * Rabs xi * e).
    { apply Rmult_le_pos; [apply Rmult_le_pos; lra | lra]. }
    assert (Hm : 2 * PI ^ 2 * Rabs xi * e <= 2 * PI ^ 2 * poissonBound eps (S n) * expDecay n).
    { apply Rmult_le_compat; [apply Rmult_le_pos; lra | lra | | lra].
      apply Rmult_le_compat_l; lra. }
    apply Rmult_le_compat; lra.
  - intro n. cbv beta. unfold poissonBound.
    replace (2 * PI ^ 2 * (INR (S n) / eps) * expDecay n *
      (2 * PI ^ 2 * (INR (S n) / eps) * expDecay n) * (2 * (INR (S n) / eps)))
      with (8 * PI ^ 4 / (eps * eps * eps) *
        (INR (S n) * INR (S n) * INR (S n) * (expDecay n * expDecay n))) by (field; lra).
    apply Rmult_le_compat_l; [| apply decay_bound3].
    pose proof (pow_lt PI 4 Hp). unfold Rdiv. apply Rmult_le_pos; [lra |].
    left. apply Rinv_0_lt_compat. apply Rmult_lt_0_compat; [nra | exact He].
Qed.

Definition derivL2 (eps : R) (He : 0 < eps) : ComplexL2 :=
  truncL2 (derivPhi eps) (poissonBound eps) (fun n => poissonBound_nonneg eps n He)
    (derivPhi_continuous eps) (deriv_truncCauchy eps He).

Lemma deriv_limit (eps x : R) : 0 < eps ->
  (Ci * IRC (2 * PI ^ 2) * - (/ wLeft eps x * / wLeft eps x) +
   Ci * IRC (2 * PI ^ 2) * (/ wRight eps x * / wRight eps x))%C =
  IRC (- (2 * eps * x) / (eps ^ 2 + x ^ 2) ^ 2).
Proof.
  intro He. pose proof PI_RGT_0 as Hp.
  assert (Hq : 0 < eps * eps + x * x) by nra.
  assert (Hd : 0 < PI * PI * (eps * eps + x * x)) by (apply Rmult_lt_0_compat; nra).
  unfold wLeft, wRight, Ci, IRC, R_R_to_C.
  apply injective_projections; simpl; field; repeat split; nra.
Qed.

Lemma deriv_hilbert_limit (eps x : R) : 0 < eps ->
  (Ci * (Ci * IRC (2 * PI ^ 2)) * - (/ wLeft eps x * / wLeft eps x) +
   - Ci * (Ci * IRC (2 * PI ^ 2)) * (/ wRight eps x * / wRight eps x))%C =
  IRC ((eps ^ 2 - x ^ 2) / (eps ^ 2 + x ^ 2) ^ 2).
Proof.
  intro He. pose proof PI_RGT_0 as Hp.
  assert (Hq : 0 < eps * eps + x * x) by nra.
  assert (Hd : 0 < PI * PI * (eps * eps + x * x)) by (apply Rmult_lt_0_compat; nra).
  unfold wLeft, wRight, Ci, IRC, R_R_to_C.
  apply injective_projections; simpl; field; repeat split; nra.
Qed.

Lemma deriv_cv (eps x : R) (He : 0 < eps) :
  Cseq_cv (fun n => fourierInvApprox (trunc (poissonBound eps n) (derivPhi eps))
    (poissonBound eps n) x) (IRC (- (2 * eps * x) / (eps ^ 2 + x ^ 2) ^ 2)).
Proof.
  rewrite <- (deriv_limit eps x He).
  apply (fourierInv_cv_texp (fun n => trunc (poissonBound eps n) (derivPhi eps)) eps x
    (Ci * IRC (2 * PI ^ 2))%C (Ci * IRC (2 * PI ^ 2))%C He).
  - intros n xi Hxi. cbv beta. rewrite trunc_in by (apply Rabs_le; lra).
    apply integrand_t_neg; [lra |]. apply derivPhi_eq.
  - intros n xi Hxi. cbv beta. rewrite trunc_in by (apply Rabs_le; lra).
    apply integrand_t_pos; [lra |]. apply derivPhi_eq.
Qed.

Lemma deriv_hilbert_cv (eps x : R) (He : 0 < eps) :
  Cseq_cv (fun n => fourierInvApprox
    (fun xi => hilbertSymbol xi * trunc (poissonBound eps n) (derivPhi eps) xi)%C
    (poissonBound eps n) x) (IRC ((eps ^ 2 - x ^ 2) / (eps ^ 2 + x ^ 2) ^ 2)).
Proof.
  rewrite <- (deriv_hilbert_limit eps x He).
  apply (fourierInv_cv_texp
    (fun n xi => hilbertSymbol xi * trunc (poissonBound eps n) (derivPhi eps) xi)%C eps x
    (Ci * (Ci * IRC (2 * PI ^ 2)))%C (- Ci * (Ci * IRC (2 * PI ^ 2)))%C He).
  - intros n xi Hxi. cbv beta. rewrite trunc_in by (apply Rabs_le; lra).
    rewrite (hilbertSymbol_of_neg xi) by lra.
    apply integrand_t_neg; [lra |]. rewrite derivPhi_eq. ring.
  - intros n xi Hxi. cbv beta. rewrite trunc_in by (apply Rabs_le; lra).
    rewrite (hilbertSymbol_of_pos xi) by lra.
    apply integrand_t_pos; [lra |]. rewrite derivPhi_eq. ring.
Qed.

(* PDE.Analysis.isHilbertPair_deriv_poisson *)
Theorem isHilbertPair_deriv_poisson (eps : R) : 0 < eps ->
  IsHilbertPair (fun x => - (2 * eps * x) / (eps ^ 2 + x ^ 2) ^ 2)
    (fun x => (eps ^ 2 - x ^ 2) / (eps ^ 2 + x ^ 2) ^ 2).
Proof.
  intro He. exists (derivL2 eps He).
  split; apply null_empty; intros x Hx; apply Hx; symmetry; apply l2coe_of_cv.
  - exact (deriv_cv eps x He).
  - exact (deriv_hilbert_cv eps x He).
Qed.

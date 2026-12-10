(** * Complex L^2(R), its Fourier transform and the Hilbert transform as a Fourier multiplier

    Source: PDE/Analysis/Fourier/HilbertTransform.lean and HilbertTransform/RealPair.lean of
    PDEAtlas. There [ComplexL2] is Mathlib's [Lp ℂ 2 volume], the Fourier transform is
    Mathlib's L^2 Fourier transform [Lp.fourierTransformₗᵢ], normalized as
    [𝓕 f (ξ) = ∫ e^(-2πixξ) f(x) dx] and [𝓕⁻ g (x) = ∫ e^(2πixξ) g(ξ) dξ] on L^1 ∩ L^2, and
    [hilbertTransform f = 𝓕⁻ (hilbertMultiplier (𝓕 f))], where [hilbertMultiplier] is
    multiplication by [hilbertSymbol ξ = -i sgn ξ].

    The Rocq standard library has no measure theory, so complex L^2(R) is modelled on the
    Fourier side, through Plancherel's theorem. An element [f : ComplexL2] is given by a
    sequence [g_n = l2_seq f n] of approximants of its Fourier transform:

    - each [g_n] is bounded, zero outside [[-B_n, B_n]] ([B_n = l2_bound f n]), and has
      Riemann integrable real and imaginary parts on every compact interval;
    - the sequence is rapidly Cauchy in L^2: [∫ |g_(n+1) - g_n|^2 <= K 4^(-n)], the
      integral being over [[-M, M]] with [M = max B_n B_(n+1)], outside of which both
      functions vanish.

    The function [l2coe f] of [f] is the pointwise limit of the inverse Fourier integrals
    [fourierInvApprox g_n B_n x = ∫_(-B_n)^(B_n) e^(2πixξ) g_n(ξ) dξ] where the limit exists,
    and 0 elsewhere. [hilbertTransform f] multiplies every approximant by [hilbertSymbol]:
    on the Fourier side it is the source's [hilbertMultiplier], between [𝓕] and [𝓕⁻].
    Null sets and equality almost everywhere are those of Lebesgue measure: a null set can
    be covered by countably many open intervals of arbitrarily small total length (Lebesgue
    outer measure zero, which is what [=ᵐ[volume]] asks of the set where two functions
    differ).

    Why [IsHilbertPair] below means the source's [IsHilbertPair]:

    - Every [f : ComplexL2] stands for an L^2 class. Since [‖g_(n+1) - g_n‖_2 <= √K 2^(-n)],
      the [g_n] converge in L^2 to some [G]. Each [g_n] is in L^1 ∩ L^2, where the L^2
      inverse Fourier transform is the integral [fourierInvApprox g_n B_n]. By Plancherel
      ([‖𝓕⁻ h‖_2 = ‖h‖_2]) the functions [h_n = fourierInvApprox g_n B_n] satisfy
      [Σ ‖h_(n+1) - h_n‖_2 < ∞], so they converge to [𝓕⁻ G] in L^2 and almost everywhere
      (W. Rudin, Real and Complex Analysis, 3rd ed., Theorems 3.12 and 9.13). Hence
      [l2coe f = 𝓕⁻ G] almost everywhere. The multiplied sequence [hilbertSymbol g_n] is
      again rapidly Cauchy ([|hilbertSymbol| <= 1]) with limit [hilbertSymbol G], so
      [l2coe (hilbertTransform f) = 𝓕⁻ (hilbertSymbol G)] almost everywhere, which is the
      source's [hilbertTransform (𝓕⁻ G)] since [𝓕 (𝓕⁻ G) = G].
    - Every L^2 class [F] arises in this way: compactly supported step functions are dense
      in L^2, so [𝓕 F] has such approximants [g_n] with [‖g_n - 𝓕 F‖_2 <= 2^(-n) / 3], and
      then [‖g_(n+1) - g_n‖_2^2 <= 4^(-n)].

    So [IsHilbertPair omega v] (there is [f] with [omega = f] and [v = hilbertTransform f]
    almost everywhere) holds exactly when the source's does. *)

From Stdlib Require Import Reals Lra Lia Classical.
From Coqtail.Complex Require Import Complex Csequence Csequence_facts.
From Coqtail.Reals Require Import Rintegral.
From PDEPort Require Import PDEBase PDEComplexIntegral PDERiemannFacts.

Local Abbreviation C := Cdefinitions.C.
Local Open Scope R_scope.

(** ** Definitions *)

(* [f] is Riemann integrable on [[a, b]] (or [[b, a]]). *)
Definition RI (f : R -> R) (a b : R) : Prop := inhabited (Riemann_integrable f a b).

(* [e(y) = exp(2πiy)]. *)
Definition expi (y : R) : C := (cos (2 * PI * y), sin (2 * PI * y)).

(* Bounded, zero outside [[-B, B]], with Riemann integrable real and imaginary parts on
   every compact interval. *)
Definition Approximant (g : R -> C) (B : R) : Prop :=
  (forall xi, B < Rabs xi -> g xi = C0) /\
  (exists M, forall xi, Cnorm (g xi) <= M) /\
  (forall a b, RI (fun xi => Cre (g xi)) a b /\ RI (fun xi => Cim (g xi)) a b).

(* The inverse Fourier integral [∫_(-B)^B e^(2πixξ) g(ξ) dξ]. *)
Definition fourierInvApprox (g : R -> C) (B x : R) : C :=
  CInt (fun xi => (expi (xi * x) * g xi)%C) (- B) B.

(* An element of complex L^2(R), given by approximants of its Fourier transform. *)
Record ComplexL2 : Type := mkComplexL2 {
  l2_seq : nat -> R -> C;
  l2_bound : nat -> R;
  l2_approximant : forall n, Approximant (l2_seq n) (l2_bound n);
  l2_cauchy : exists K, forall n, exists I,
    inhabited (Rint (fun xi => Cnorm_sqr (l2_seq (S n) xi - l2_seq n xi)%C)
      (- Rmax (l2_bound n) (l2_bound (S n))) (Rmax (l2_bound n) (l2_bound (S n))) I) /\
    I <= K * (/ 4) ^ n }.

(* The function of [f]: the limit of the inverse Fourier integrals of its approximants. *)
Definition l2coe (f : ComplexL2) (x : R) : C :=
  C_iota (Cseq_cv (fun n => fourierInvApprox (l2_seq f n) (l2_bound f n) x)).

(* Lebesgue null sets: covered by countably many open intervals [(a_k, b_k)] of total length
   at most [eps], for every [eps > 0]. *)
Definition null (N : R -> Prop) : Prop :=
  forall eps, 0 < eps -> exists a b : nat -> R, (forall k, a k <= b k) /\
    (forall x, N x -> exists k, a k < x < b k) /\
    (forall n, sum_f_R0 (fun k => b k - a k) n <= eps).

(* [f =ᵐ[volume] g]. *)
Definition ae_eq (f g : R -> C) : Prop := null (fun x => f x <> g x).

(* The Fourier multiplier of the Hilbert transform, [-i sgn ξ], with the value 0 at 0. *)
Definition hilbertSymbol (xi : R) : C :=
  if Rlt_dec xi 0 then Ci else if Rlt_dec 0 xi then (- Ci)%C else C0.

(** ** The Hilbert symbol *)

Lemma hilbertSymbol_zero : hilbertSymbol 0 = C0.
Proof.
  unfold hilbertSymbol. destruct (Rlt_dec 0 0) as [H | _]; [lra |].
  destruct (Rlt_dec 0 0) as [H | _]; [lra | reflexivity].
Qed.

Lemma hilbertSymbol_of_neg (xi : R) : xi < 0 -> hilbertSymbol xi = Ci.
Proof.
  intro H. unfold hilbertSymbol. destruct (Rlt_dec xi 0) as [_ | Hn]; [reflexivity | lra].
Qed.

Lemma hilbertSymbol_of_pos (xi : R) : 0 < xi -> hilbertSymbol xi = (- Ci)%C.
Proof.
  intro H. unfold hilbertSymbol. destruct (Rlt_dec xi 0) as [Hn | _]; [lra |].
  destruct (Rlt_dec 0 xi) as [_ | Hn]; [reflexivity | lra].
Qed.

Local Lemma Cnorm_Ci : Cnorm Ci = 1.
Proof.
  unfold Cnorm, Cnorm_sqr. simpl. replace (0 * 0 + 1 * 1) with 1 by ring. apply sqrt_1.
Qed.

Lemma norm_hilbertSymbol_of_ne_zero (xi : R) : xi <> 0 -> Cnorm (hilbertSymbol xi) = 1.
Proof.
  intro H. destruct (Rdichotomy _ _ H) as [Hn | Hp].
  - rewrite (hilbertSymbol_of_neg xi Hn). apply Cnorm_Ci.
  - rewrite (hilbertSymbol_of_pos xi Hp), Cnorm_opp. apply Cnorm_Ci.
Qed.

Lemma norm_hilbertSymbol_le_one (xi : R) : Cnorm (hilbertSymbol xi) <= 1.
Proof.
  destruct (Req_dec xi 0) as [H | H].
  - subst xi. rewrite hilbertSymbol_zero. unfold Cnorm, Cnorm_sqr. simpl.
    replace (0 * 0 + 0 * 0) with 0 by ring. rewrite sqrt_0. lra.
  - rewrite (norm_hilbertSymbol_of_ne_zero xi H). apply Rle_refl.
Qed.

Lemma hilbertSymbol_sq_of_ne_zero (xi : R) :
  xi <> 0 -> (hilbertSymbol xi * hilbertSymbol xi)%C = (- C1)%C.
Proof.
  intro H. destruct (Rdichotomy _ _ H) as [Hn | Hp].
  - rewrite (hilbertSymbol_of_neg xi Hn). apply injective_projections; simpl; ring.
  - rewrite (hilbertSymbol_of_pos xi Hp). apply injective_projections; simpl; ring.
Qed.

Local Lemma Cre_hilbert_neg (xi : R) (z : C) : xi < 0 -> Cre (hilbertSymbol xi * z)%C = - Cim z.
Proof. intro H. rewrite (hilbertSymbol_of_neg xi H). destruct z as [x y]. simpl. ring. Qed.

Local Lemma Cim_hilbert_neg (xi : R) (z : C) : xi < 0 -> Cim (hilbertSymbol xi * z)%C = Cre z.
Proof. intro H. rewrite (hilbertSymbol_of_neg xi H). destruct z as [x y]. simpl. ring. Qed.

Local Lemma Cre_hilbert_pos (xi : R) (z : C) : 0 < xi -> Cre (hilbertSymbol xi * z)%C = Cim z.
Proof. intro H. rewrite (hilbertSymbol_of_pos xi H). destruct z as [x y]. simpl. ring. Qed.

Local Lemma Cim_hilbert_pos (xi : R) (z : C) :
  0 < xi -> Cim (hilbertSymbol xi * z)%C = - Cre z.
Proof. intro H. rewrite (hilbertSymbol_of_pos xi H). destruct z as [x y]. simpl. ring. Qed.

Local Lemma Cnorm_sqr_hilbert (xi : R) (z w : C) : xi <> 0 ->
  Cnorm_sqr (hilbertSymbol xi * z - hilbertSymbol xi * w)%C = Cnorm_sqr (z - w)%C.
Proof.
  intro H. destruct z as [x y], w as [u v]. destruct (Rdichotomy _ _ H) as [Hn | Hp].
  - rewrite (hilbertSymbol_of_neg xi Hn). unfold Cnorm_sqr. simpl. ring.
  - rewrite (hilbertSymbol_of_pos xi Hp). unfold Cnorm_sqr. simpl. ring.
Qed.

(** ** The Hilbert transform *)

Lemma hilbert_approximant (g : R -> C) (B : R) :
  Approximant g B -> Approximant (fun xi => (hilbertSymbol xi * g xi)%C) B.
Proof.
  intros [Hz [[M HM] Hri]]. split; [| split].
  - intros xi Hxi. rewrite (Hz xi Hxi). apply Cmult_0_r.
  - exists M. intro xi. rewrite Cnorm_Cmult.
    pose proof (norm_hilbertSymbol_le_one xi). pose proof (Cnorm_pos (g xi)).
    specialize (HM xi).
    apply Rle_trans with (1 * Cnorm (g xi)); [apply Rmult_le_compat_r; assumption | lra].
  - intros a b. destruct (Hri a b) as [[pre] [pim]]. split; constructor.
    + apply (Riemann_integrable_split0 (fun xi => - Cim (g xi)) (fun xi => Cim (g xi))).
      * intros xi Hxi. cbv beta. apply Cre_hilbert_neg. exact Hxi.
      * intros xi Hxi. cbv beta. apply Cre_hilbert_pos. exact Hxi.
      * exact (Riemann_integrable_Ropp pim).
      * exact pim.
    + apply (Riemann_integrable_split0 (fun xi => Cre (g xi)) (fun xi => - Cre (g xi))).
      * intros xi Hxi. cbv beta. apply Cim_hilbert_neg. exact Hxi.
      * intros xi Hxi. cbv beta. apply Cim_hilbert_pos. exact Hxi.
      * exact pre.
      * exact (Riemann_integrable_Ropp pre).
Qed.

Lemma hilbert_cauchy (f : ComplexL2) : exists K, forall n, exists I,
  inhabited (Rint (fun xi =>
      Cnorm_sqr (hilbertSymbol xi * l2_seq f (S n) xi - hilbertSymbol xi * l2_seq f n xi)%C)
    (- Rmax (l2_bound f n) (l2_bound f (S n))) (Rmax (l2_bound f n) (l2_bound f (S n))) I) /\
  I <= K * (/ 4) ^ n.
Proof.
  destruct (l2_cauchy f) as [K HK]. exists K. intro n. destruct (HK n) as [I [[HI] Hle]].
  exists I. split; [| exact Hle]. constructor.
  apply (Rint_point (fun xi => Cnorm_sqr (l2_seq f (S n) xi - l2_seq f n xi)%C) _ _ _ 0 I);
    [| exact HI].
  intros xi Hxi. apply Cnorm_sqr_hilbert. exact Hxi.
Qed.

(* [hilbertTransform f = 𝓕⁻ (hilbertMultiplier (𝓕 f))]: the Fourier-side approximants are
   multiplied by the symbol. *)
Definition hilbertTransform (f : ComplexL2) : ComplexL2 :=
  mkComplexL2 (fun n xi => (hilbertSymbol xi * l2_seq f n xi)%C) (l2_bound f)
    (fun n => hilbert_approximant (l2_seq f n) (l2_bound f n) (l2_approximant f n))
    (hilbert_cauchy f).

(** ** Hilbert pairs (PDE.Analysis.IsHilbertPair) *)

(* [v] represents the Hilbert transform of [omega]: there is [f] in complex L^2 with
   [omega = f] and [v = hilbertTransform f] almost everywhere. *)
Definition IsHilbertPair (omega v : R -> R) : Prop :=
  exists f : ComplexL2,
    ae_eq (fun x => IRC (omega x)) (l2coe f) /\
    ae_eq (fun x => IRC (v x)) (l2coe (hilbertTransform f)).

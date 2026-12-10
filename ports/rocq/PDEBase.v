(** * Unique choice and decidability without the axiom of choice

    The port rests only on the axioms of the Rocq standard library: the classical Dedekind
    reals ([ClassicalDedekindReals.sig_not_dec], [sig_forall_dec]), functional
    extensionality and excluded middle. None of the definitions below uses a choice
    operator ([epsilon], [constructive_indefinite_description] or
    [excluded_middle_informative]).

    [R_iota] and [C_iota] pick the unique element of a set when there is one; the lemmas
    below also cover the case where no unique element exists. *)

From Stdlib Require Import Reals Lra Classical.
From Coqtail.Complex Require Import Complex.

Local Abbreviation C := Cdefinitions.C.
Local Open Scope R_scope.

(** Informative excluded middle, from the decidability of double negation that the
    standard library's real numbers assume. *)
Definition pdec (P : Prop) : {P} + {~ P} :=
  match ClassicalDedekindReals.sig_not_dec P with
  | left H => left (NNPP P H)
  | right H => right H
  end.

(** ** Definite description for real numbers *)

(* The unique real number with property [P], or 0 when there is none. It is the least upper
   bound of the numbers below the witness, which exists by completeness of the reals. *)
Local Definition iota_set (P : R -> Prop) (y : R) : Prop :=
  (exists x, P x /\ (forall x', P x' -> x' = x) /\ y <= x) \/
  (~ (exists x, P x /\ (forall x', P x' -> x' = x)) /\ y <= 0).

Local Lemma iota_set_bound (P : R -> Prop) : bound (iota_set P).
Proof.
  destruct (classic (exists x, P x /\ (forall x', P x' -> x' = x))) as [[x [Hx Hu]] | Hn].
  - exists (Rmax x 0). intros y [[x' [Hx' [Hu' Hy]]] | [_ Hy]].
    + rewrite <- (Hu' x Hx) in Hy. eapply Rle_trans; [exact Hy | apply Rmax_l].
    + eapply Rle_trans; [exact Hy | apply Rmax_r].
  - exists 0. intros y [[x' [Hx' [Hu' Hy]]] | [_ Hy]].
    + exfalso. apply Hn. exists x'. split; assumption.
    + exact Hy.
Qed.

Local Lemma iota_set_inhabited (P : R -> Prop) : exists y, iota_set P y.
Proof.
  destruct (classic (exists x, P x /\ (forall x', P x' -> x' = x))) as [[x [Hx Hu]] | Hn].
  - exists x. left. exists x. repeat split; [exact Hx | exact Hu | apply Rle_refl].
  - exists 0. right. split; [exact Hn | apply Rle_refl].
Qed.

Definition R_iota (P : R -> Prop) : R :=
  proj1_sig (completeness (iota_set P) (iota_set_bound P) (iota_set_inhabited P)).

Lemma R_iota_spec (P : R -> Prop) (x : R) :
  P x -> (forall x', P x' -> x' = x) -> R_iota P = x.
Proof.
  intros Hx Hu. unfold R_iota.
  destruct (completeness _ _ _) as [m [Hub Hlub]]. simpl.
  apply Rle_antisym.
  - apply Hlub. intros y [[x' [Hx' [Hu' Hy]]] | [Hn Hy]].
    + rewrite <- (Hu' x Hx) in Hy. exact Hy.
    + exfalso. apply Hn. exists x. split; assumption.
  - apply Hub. left. exists x. repeat split; [exact Hx | exact Hu | apply Rle_refl].
Qed.

Lemma R_iota_none (P : R -> Prop) :
  ~ (exists x, P x /\ (forall x', P x' -> x' = x)) -> R_iota P = 0.
Proof.
  intros Hn. unfold R_iota.
  destruct (completeness _ _ _) as [m [Hub Hlub]]. simpl.
  apply Rle_antisym.
  - apply Hlub. intros y [[x' [Hx' [Hu' Hy]]] | [_ Hy]].
    + exfalso. apply Hn. exists x'. split; assumption.
    + exact Hy.
  - apply Hub. right. split; [exact Hn | apply Rle_refl].
Qed.

Lemma R_iota_empty (P : R -> Prop) : (forall x, ~ P x) -> R_iota P = 0.
Proof.
  intros Hn. apply R_iota_none. intros [x [Hx _]]. exact (Hn x Hx).
Qed.

(** ** Definite description for complex numbers, componentwise *)

Definition C_iota (P : C -> Prop) : C :=
  (R_iota (fun x => exists z, P z /\ Cre z = x), R_iota (fun y => exists z, P z /\ Cim z = y)).

Lemma C_iota_spec (P : C -> Prop) (z : C) :
  P z -> (forall z', P z' -> z' = z) -> C_iota P = z.
Proof.
  intros Hz Hu. destruct z as [x y]. unfold C_iota. f_equal.
  - apply R_iota_spec; [exists (x, y); split; [exact Hz | reflexivity] |].
    intros x' [z' [Hz' <-]]. rewrite (Hu z' Hz'). reflexivity.
  - apply R_iota_spec; [exists (x, y); split; [exact Hz | reflexivity] |].
    intros y' [z' [Hz' <-]]. rewrite (Hu z' Hz'). reflexivity.
Qed.

Lemma C_iota_empty (P : C -> Prop) : (forall z, ~ P z) -> C_iota P = (0, 0).
Proof.
  intros Hn. unfold C_iota. f_equal; apply R_iota_empty; intros x [z [Hz _]]; exact (Hn z Hz).
Qed.

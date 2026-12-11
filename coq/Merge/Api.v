(** * Merge/Api.v — shared vocabulary

    This file fixes the abstract types shared by every other module.  It
    contains no executable code and no proof of interest; everything here is
    extracted away.  The interesting content is:

    * [Chan] with a fixed total order [chan_lt] = A before B.  Every layer
      reuses this single definition, which is what makes equal-timestamp
      output deterministic.
    * [Reading] = a timestamp in some clock domain plus a payload.
    * [gen] — a stream epoch.  A restart bumps it so readings from an older
      incarnation of the same channel can be recognised and rejected.

    [Event] (Data / Tick / Stop) is declared in [Merge/Exec.v] together with
    the per-channel protocol that consumes it. *)

From Coq Require Import List Arith Lia.
Import ListNotations.

Set Implicit Arguments.

(** ** Channels *)

Inductive Chan : Set := A | B.

Definition chan_eq_dec : forall (x y : Chan), {x = y} + {x <> y}.
Proof. decide equality. Defined.

(** The agreed total order: A before B. *)
Definition chan_lt (x y : Chan) : bool :=
  match x, y with A, B => true | _, _ => false end.

Definition chan_le (x y : Chan) : bool :=
  match x, y with B, A => false | _, _ => true end.

Definition other (c : Chan) : Chan :=
  match c with A => B | B => A end.

Lemma chan_lt_irrefl : forall c, chan_lt c c = false.
Proof. destruct c; reflexivity. Qed.

Lemma chan_lt_asym : forall x y, chan_lt x y = true -> chan_lt y x = false.
Proof. destruct x, y; simpl; congruence. Qed.

Lemma chan_lt_total : forall x y, x <> y -> chan_lt x y = true \/ chan_lt y x = true.
Proof.
  intros x y H. destruct x, y; simpl in *; try contradiction; auto.
Qed.

Lemma other_invol : forall c, other (other c) = c.
Proof. destruct c; reflexivity. Qed.

Lemma other_neq : forall c, other c <> c.
Proof. destruct c; discriminate. Qed.

(** ** Readings *)

Definition ts := nat.
Definition amt := nat.

Record Reading : Set := mkReading {
  r_ts  : ts;
  r_amt : amt
}.

Definition reading_eq_dec : forall (x y : Reading), {x = y} + {x <> y}.
Proof. decide equality; apply Nat.eq_dec. Defined.

(** Stream epoch: bumped by a restart. *)
Definition gen := nat.

(** A progress watermark: "no reading below [w] can arrive on this channel". *)
Definition Watermark := ts.

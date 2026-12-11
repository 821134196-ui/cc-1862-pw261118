(** * Merge/Order.v — entry order and its algebra

    A merged *entry* is a channel tag paired with a reading.  Entries are
    ordered by timestamp, ties broken in favour of channel A:

      (c1, r1) < (c2, r2)  iff  r1.ts < r2.ts
                                 \/ (r1.ts = r2.ts /\ c1 = A /\ c2 = B)

    Within one channel timestamps are strictly increasing, so on every pair of
    entries that can co-exist (["comparable"]) this is a strict linear order.
    The order is implemented with [Nat.compare]; the propositional view
    [entry_lt_prop] is what the proofs use. *)

From Coq Require Import List Arith Lia Bool.
From Merge Require Import Api.
Import ListNotations.

Set Implicit Arguments.

Definition Entry := (Chan * Reading)%type.

Definition entry_ts (e : Entry) : ts := r_ts (snd e).
Definition entry_chan (e : Entry) : Chan := fst e.

Definition entry_lt_prop (x y : Entry) : Prop :=
  r_ts (snd x) < r_ts (snd y) \/
  (r_ts (snd x) = r_ts (snd y) /\ chan_lt (fst x) (fst y) = true).

Definition entry_lt (x y : Entry) : bool :=
  match Nat.compare (r_ts (snd x)) (r_ts (snd y)) with
  | Lt => true
  | Gt => false
  | Eq => chan_lt (fst x) (fst y)
  end.

Lemma entry_lt_spec :
  forall x y, entry_lt x y = true <-> entry_lt_prop x y.
Proof.
  intros [cx rx] [cy ry]. unfold entry_lt, entry_lt_prop; simpl.
  destruct (Nat.compare (r_ts rx) (r_ts ry)) eqn:E.
  - apply Nat.compare_eq_iff in E.
    split.
    + intro H. right. split; auto.
    + intro H. destruct H as [H | [H Hc]]; [lia | ]. exact Hc.
  - apply Nat.compare_lt_iff in E.
    split.
    + intro H0. left; auto.
    + intro H0. reflexivity.
  - apply Nat.compare_gt_iff in E.
    split.
    + intro H. discriminate H.
    + intro H. destruct H as [H | [H Hc]]; lia.
Qed.

(** Entries that can legitimately coexist: differing in timestamp or channel.
    Same-channel, same-timestamp entries violate strict increase and are
    excluded by the input contract. *)
Definition comparable (x y : Entry) : Prop :=
  r_ts (snd x) <> r_ts (snd y) \/ fst x <> fst y.

Lemma entry_lt_false_spec :
  forall x y, entry_lt x y = false <-> ~ entry_lt_prop x y.
Proof.
  intros x y. split.
  - intro H. intro Hp. apply entry_lt_spec in Hp. rewrite H in Hp. discriminate.
  - intro H. destruct (entry_lt x y) eqn:E; auto.
    exfalso. apply H. apply entry_lt_spec; auto.
Qed.

Lemma chan_lt_eq_true : forall x y, chan_lt x y = true -> x = A /\ y = B.
Proof. destruct x, y; simpl; intros H; try discriminate; auto. Qed.

Lemma entry_lt_irrefl : forall x, entry_lt x x = false.
Proof.
  intro x. apply entry_lt_false_spec. unfold entry_lt_prop.
  destruct x as [c r]; cbn [snd fst]. intros [H | [_ Hc]]; [lia | ].
  destruct c; cbn in *; discriminate.
Qed.

Lemma entry_lt_neq : forall x y, entry_lt x y = true -> x <> y.
Proof.
  intros x y H E. subst. rewrite entry_lt_irrefl in H. discriminate.
Qed.

Lemma entry_lt_prop_irrefl : forall x, ~ entry_lt_prop x x.
Proof.
  intros x H. apply entry_lt_spec in H. rewrite entry_lt_irrefl in H. discriminate.
Qed.

Lemma entry_lt_prop_chan_lt :
  forall x y, entry_lt_prop x y ->
    r_ts (snd x) < r_ts (snd y) \/
    (r_ts (snd x) = r_ts (snd y) /\ fst x = A /\ fst y = B).
Proof.
  intros x y [H | [H Hc]]; [left; auto | right].
  split; [auto | apply chan_lt_eq_true; auto].
Qed.

(** Comparability: the order is total and antisymmetric there. *)
Lemma entry_lt_tot :
  forall x y, comparable x y ->
    entry_lt x y = true \/ entry_lt y x = true.
Proof.
  intros [cx rx] [cy ry] [Hts | Hc].
  - destruct (lt_eq_lt_dec (r_ts rx) (r_ts ry)) as [[H | H] | H].
    + left. apply entry_lt_spec. left; auto.
    + exfalso; apply Hts; auto.
    + right. apply entry_lt_spec. left; auto.
  - destruct (lt_eq_lt_dec (r_ts rx) (r_ts ry)) as [[H | H] | H].
    + left. apply entry_lt_spec. left; auto.
    + subst. apply chan_lt_total in Hc. destruct Hc as [Hc | Hc].
      * left. apply entry_lt_spec. right. split; auto.
      * right. apply entry_lt_spec. right. split; auto.
    + right. apply entry_lt_spec. left; auto.
Qed.

Lemma chan_lt_total :
  forall x y, x <> y -> chan_lt x y = true \/ chan_lt y x = true.
Proof.
  intros x y H. destruct x, y; simpl in *; try contradiction; auto.
Qed.

Lemma entry_lt_asym :
  forall x y, comparable x y -> entry_lt x y = true -> entry_lt y x = false.
Proof.
  intros x y Hc Hxy. apply entry_lt_false_spec.
  apply entry_lt_spec in Hxy.
  destruct x as [cx rx], y as [cy ry]; cbn [snd fst] in *.
  destruct Hxy as [Hxy | [Hxy Hcl]]; destruct Hc as [Hc | Hc].
  - intros [H' | [H' _]]; lia.
  - intros [H' | [H' _]]; lia.
  - intros [H' | [H' _]]; lia.
  - apply chan_lt_eq_true in Hcl. destruct Hcl as [E1 E2]. subst.
    intros [H' | [H' Hcl2]]; [lia | ].
    revert E1 E2. cbn. destruct cx, cy; cbn in *; intros E1 E2; discriminate.
Qed.

Lemma entry_lt_trans :
  forall x y z, entry_lt x y = true -> entry_lt y z = true -> entry_lt x z = true.
Proof.
  intros x y z H1 H2. apply entry_lt_spec. apply entry_lt_spec in H1.
  apply entry_lt_spec in H2. unfold entry_lt_prop in *.
  destruct x as [cx rx], y as [cy ry], z as [cz rz]; cbn [snd fst] in *.
  destruct H1 as [H1 | [H1 Hc1]]; destruct H2 as [H2 | [H2 Hc2]].
  - left; lia.
  - left; lia.
  - left; lia.
  - right. split; [lia | ].
    apply chan_lt_eq_true in Hc1. destruct Hc1 as [E1 E2].
    apply chan_lt_eq_true in Hc2. destruct Hc2 as [_ E3]. subst.
    cbn. reflexivity.
Qed.

(** Timestamp-only consequences. *)
Lemma entry_lt_ts_lt :
  forall x y, r_ts (snd x) < r_ts (snd y) -> entry_lt x y = true.
Proof.
  intros x y H. apply entry_lt_spec. unfold entry_lt_prop. left; auto.
Qed.

Lemma entry_lt_ts_gt :
  forall x y, r_ts (snd y) < r_ts (snd x) -> entry_lt x y = false.
Proof.
  intros x y H. apply entry_lt_false_spec. unfold entry_lt_prop.
  intros [H' | [H' _]]; lia.
Qed.

Lemma entry_lt_eq_ts_A_B :
  forall (c d : Chan) (r : Reading), c = A -> d = B ->
    entry_lt (c, r) (d, r) = true.
Proof.
  intros c d r -> ->. apply entry_lt_spec. unfold entry_lt_prop.
  cbn [snd fst]. right. split; auto.
Qed.

Lemma entry_lt_eq_ts_not_B_A :
  forall (r : Reading), entry_lt (B, r) (A, r) = false.
Proof.
  intros r. apply entry_lt_false_spec. unfold entry_lt_prop.
  cbn [snd fst]. intros [H | [H Hc]]; [lia | discriminate Hc].
Qed.

Lemma entry_lt_chan_ts_le :
  forall x y, entry_lt x y = true -> r_ts (snd x) <= r_ts (snd y).
Proof.
  intros x y H. apply entry_lt_spec in H.
  destruct H as [H | [H _]]; lia.
Qed.

Lemma entry_lt_to_inv :
  forall x y, entry_lt x y = true ->
    r_ts (snd x) < r_ts (snd y) \/
    (r_ts (snd x) = r_ts (snd y) /\ fst x = A /\ fst y = B).
Proof. intros x y H. apply entry_lt_prop_chan_lt. apply entry_lt_spec; auto. Qed.


(** ** Head-relative sortedness and head-minimality *)

Fixpoint SortedE (l : list Entry) : Prop :=
  match l with
  | [] => True
  | [_] => True
  | x :: ((y :: _) as t) => entry_lt x y = true /\ SortedE t
  end.

Definition AllLt (x : Entry) (l : list Entry) : Prop :=
  forall y, In y l -> entry_lt x y = true.

Lemma SortedE_tail : forall x t, SortedE (x :: t) -> SortedE t.
Proof.
  intros x t H. destruct t as [|y t']; [exact I | ].
  simpl in H. apply H.
Qed.

Lemma SortedE_head_all : forall x t, SortedE (x :: t) -> AllLt x t.
Proof.
  intros x t. revert x. induction t as [|y t IH].
  - intros x H z Hz. contradiction.
  - intros x H z Hz. simpl in H. destruct H as [Hxy Ht].
    simpl in Hz. destruct Hz as [-> | Hin].
    + exact Hxy.
    + apply entry_lt_trans with (y := y); [exact Hxy | ].
      apply (IH y Ht). auto.
Qed.

Lemma SortedE_cons_min : forall x t, SortedE (x :: t) -> AllLt x t /\ SortedE t.
Proof. intros; split; [apply SortedE_head_all in H | apply SortedE_tail in H]; auto. Qed.

Lemma entry_lt_comparable : forall x y, entry_lt x y = true -> comparable x y.
Proof.
  intros [cx rx] [cy ry] H. apply entry_lt_spec in H.
  unfold entry_lt_prop, comparable in *; cbn [snd fst] in *.
  destruct H as [H | [H Hc]].
  - left. lia.
  - right. apply chan_lt_eq_true in Hc. destruct Hc as [-> ->]. discriminate.
Qed.

(** ** Channel projections *)

Definition isA (e : Entry) : bool :=
  match fst e with A => true | B => false end.

Definition subA (l : list Entry) : list Entry := filter isA l.
Definition subB (l : list Entry) : list Entry := filter (fun e => negb (isA e)) l.

Lemma isA_spec : forall e, isA e = true <-> fst e = A.
Proof. intros [c r]; destruct c; simpl; split; auto; discriminate. Qed.

Lemma subA_chan : forall l e, In e (subA l) -> fst e = A.
Proof.
  intros l e H. unfold subA in H. apply filter_In in H. destruct H as [_ H].
  apply isA_spec; auto.
Qed.

Lemma subB_chan : forall l e, In e (subB l) -> fst e = B.
Proof.
  intros l e H. unfold subB in H. apply filter_In in H. destruct H as [_ H].
  destruct e as [c r]; destruct c; simpl in *; try discriminate; reflexivity.
Qed.

Lemma subA_in : forall l e, fst e = A -> In e (subA l) <-> In e l.
Proof.
  intros l e Hc. unfold subA. rewrite filter_In. split.
  - intro H; apply H.
  - intro H. split; auto. apply isA_spec; auto.
Qed.

Lemma subB_in : forall l e, fst e = B -> In e (subB l) <-> In e l.
Proof.
  intros l e Hc. unfold subB. rewrite filter_In. split.
  - intros [H1 _]; exact H1.
  - intro H1. split; [exact H1 | ].
    destruct e as [c r]. simpl in Hc |- *. subst. reflexivity.
Qed.

(** ** Channel-pair characterisations

    For tagged readings the entry order reduces to timestamp comparisons with
    one tie-specific exception: at equal timestamps [A] precedes [B]. *)

Lemma entry_lt_A_A : forall r s,
  entry_lt (A, r) (A, s) = Nat.ltb (r_ts r) (r_ts s).
Proof.
  intros. unfold entry_lt; cbn [fst snd].
  destruct (Nat.compare (r_ts r) (r_ts s)) eqn:E.
  - apply Nat.compare_eq_iff in E. rewrite <- E. symmetry. apply Nat.ltb_irrefl.
  - apply Nat.compare_lt_iff in E. symmetry. apply Nat.ltb_lt; auto.
  - apply Nat.compare_gt_iff in E. symmetry. apply Nat.ltb_ge; lia.
Qed.

Lemma entry_lt_B_B : forall r s,
  entry_lt (B, r) (B, s) = Nat.ltb (r_ts r) (r_ts s).
Proof.
  intros. unfold entry_lt; cbn [fst snd].
  destruct (Nat.compare (r_ts r) (r_ts s)) eqn:E.
  - apply Nat.compare_eq_iff in E. rewrite <- E. symmetry. apply Nat.ltb_irrefl.
  - apply Nat.compare_lt_iff in E. symmetry. apply Nat.ltb_lt; auto.
  - apply Nat.compare_gt_iff in E. symmetry. apply Nat.ltb_ge; lia.
Qed.

Lemma entry_lt_A_B : forall r s,
  entry_lt (A, r) (B, s) = Nat.leb (r_ts r) (r_ts s).
Proof.
  intros. unfold entry_lt; cbn [fst snd].
  destruct (Nat.compare (r_ts r) (r_ts s)) eqn:E.
  - apply Nat.compare_eq_iff in E. rewrite <- E. symmetry. apply Nat.leb_le; lia.
  - apply Nat.compare_lt_iff in E. symmetry. apply Nat.leb_le; lia.
  - apply Nat.compare_gt_iff in E. symmetry. apply Nat.leb_gt; lia.
Qed.

Lemma entry_lt_B_A : forall r s,
  entry_lt (B, r) (A, s) = Nat.ltb (r_ts r) (r_ts s).
Proof.
  intros. unfold entry_lt; cbn [fst snd].
  destruct (Nat.compare (r_ts r) (r_ts s)) eqn:E.
  - apply Nat.compare_eq_iff in E. rewrite <- E. symmetry. apply Nat.ltb_irrefl.
  - apply Nat.compare_lt_iff in E. symmetry. apply Nat.ltb_lt; auto.
  - apply Nat.compare_gt_iff in E. symmetry. apply Nat.ltb_ge; lia.
Qed.

Lemma entry_lt_same_A : forall r s, entry_lt (A, r) (A, s) = true -> r_ts r < r_ts s.
Proof. intros. rewrite entry_lt_A_A in H. apply Nat.ltb_lt; auto. Qed.

Lemma entry_lt_same_B : forall r s, entry_lt (B, r) (B, s) = true -> r_ts r < r_ts s.
Proof. intros. rewrite entry_lt_B_B in H. apply Nat.ltb_lt; auto. Qed.

Lemma entry_lt_A_B_le : forall r s, entry_lt (A, r) (B, s) = true -> r_ts r <= r_ts s.
Proof. intros. rewrite entry_lt_A_B in H. apply Nat.leb_le; auto. Qed.

Lemma entry_lt_B_A_lt : forall r s, entry_lt (B, r) (A, s) = true -> r_ts r < r_ts s.
Proof. intros. rewrite entry_lt_B_A in H. apply Nat.ltb_lt; auto. Qed.

(** ** The offline merge

    Fuel is matched *last*, after both lists, so that [merge_fuel f [] l] is
    definitionally [l] for every fuel: this makes the list-shape reasoning
    below straightforward.  The decreasing argument is still the fuel. *)

Fixpoint merge_fuel (fuel : nat) (l1 l2 : list Entry) : list Entry :=
  match l1 with
  | [] => l2
  | x :: t1 =>
      match l2 with
      | [] => l1
      | y :: t2 =>
          match fuel with
          | 0 => []
          | S f =>
              if entry_lt x y then x :: merge_fuel f t1 (y :: t2)
              else y :: merge_fuel f (x :: t1) t2
          end
      end
  end.

Definition merge_e (l1 l2 : list Entry) : list Entry :=
  merge_fuel (length l1 + length l2) l1 l2.

Lemma merge_e_unfold : forall l1 l2,
  merge_e l1 l2 =
    match l1, l2 with
    | [], _ => l2
    | _, [] => l1
    | x :: t1, y :: t2 =>
        if entry_lt x y then x :: merge_e t1 (y :: t2)
        else y :: merge_e (x :: t1) t2
    end.
Proof.
  intros. unfold merge_e.
  destruct l1 as [|x t1].
  - destruct l2; reflexivity.
  - destruct l2 as [|y t2]; [reflexivity|].
    cbn [length].
    replace (S (length t1) + S (length t2))
      with (S (S (length t1) + length t2)) by lia.
    cbn [merge_fuel].
    destruct (entry_lt x y).
    + f_equal.
      replace (S (length t1) + length t2)
        with (length t1 + S (length t2)) by lia. reflexivity.
    + reflexivity.
Qed.

Lemma merge_e_unfold' : forall x t1 y t2,
  merge_e (x :: t1) (y :: t2) =
    if entry_lt x y then x :: merge_e t1 (y :: t2)
    else y :: merge_e (x :: t1) t2.
Proof. intros; rewrite merge_e_unfold; reflexivity. Qed.

Lemma merge_fuel_nil_l : forall f l, length l <= f -> merge_fuel f [] l = l.
Proof.
  intros f l H. destruct f as [|f].
  - destruct l; simpl in *; [reflexivity|lia].
  - cbn [merge_fuel]. reflexivity.
Qed.

(** Insert a new strict minimum in front of a sorted list. *)
Lemma SortedE_intro : forall x t, AllLt x t -> SortedE t -> SortedE (x :: t).
Proof.
  intros x t Hl Hs. destruct t as [|y t'].
  - exact I.
  - simpl. split.
    + apply Hl. simpl; auto.
    + exact Hs.
Qed.

(** Elements of a merge come from either input. *)
Lemma merge_fuel_In : forall fuel l1 l2 e,
  length l1 + length l2 <= fuel ->
  In e (merge_fuel fuel l1 l2) <-> In e l1 \/ In e l2.
Proof.
  induction fuel as [|fuel IH]; intros l1 l2 e Hle.
  - assert (l1 = [] /\ l2 = []) as [-> ->]
      by (destruct l1, l2; simpl in *; auto; lia).
    simpl. split; [auto | intros [[] | H]; auto].
  - destruct l1 as [|x t1].
    + cbn [merge_fuel]. split; [auto | intros [[] | H]; auto].
    + destruct l2 as [|y t2].
      * cbn [merge_fuel]. split; [auto | intros [H | []]; auto].
      * cbn [merge_fuel]. destruct (entry_lt x y) eqn:E; simpl.
        -- assert (Hle' : length t1 + length (y :: t2) <= fuel) by (simpl in *; lia).
           set (HI := IH t1 (y :: t2) e Hle'). clearbody HI.
           split; intros H.
           ++ rewrite HI in H. simpl in *. tauto.
           ++ rewrite HI. simpl in *. tauto.
        -- assert (Hle' : length (x :: t1) + length t2 <= fuel) by (simpl in *; lia).
           set (HI := IH (x :: t1) t2 e Hle'). clearbody HI.
           split; intros H.
           ++ rewrite HI in H. simpl in *. tauto.
           ++ rewrite HI. simpl in *. tauto.
Qed.

Lemma In_merge_e : forall l1 l2 e, In e (merge_e l1 l2) <-> In e l1 \/ In e l2.
Proof.
  intros. apply merge_fuel_In. simpl; lia.
Qed.

(** [AllLt] is preserved by merging. *)
Lemma AllLt_merge :
  forall fuel l1 l2 x,
    length l1 + length l2 <= fuel ->
    AllLt x l1 -> AllLt x l2 -> AllLt x (merge_fuel fuel l1 l2).
Proof.
  intros fuel l1 l2 x Hle H1 H2 y Hy.
  apply merge_fuel_In in Hy; [|exact Hle].
  destruct Hy as [Hy | Hy]; [apply H1 | apply H2]; auto.
Qed.

(** Merging is sorted, provided cross-channel entries are comparable. *)
Lemma merge_fuel_sorted :
  forall fuel l1 l2,
    length l1 + length l2 <= fuel ->
    (forall x y, In x l1 -> In y l2 -> comparable x y) ->
    SortedE l1 -> SortedE l2 -> SortedE (merge_fuel fuel l1 l2).
Proof.
  induction fuel as [|fuel IH]; intros l1 l2 Hle Hc H1 H2.
  - assert (l1 = [] /\ l2 = []) as [-> ->]
      by (destruct l1, l2; simpl in *; auto; lia).
    reflexivity.
  - destruct l1 as [|x t1]; [cbn [merge_fuel]; auto|].
    destruct l2 as [|y t2]; [cbn [merge_fuel]; auto|].
    cbn [merge_fuel].
    assert (Hx1 : AllLt x t1) by (apply SortedE_head_all; auto).
    assert (Hy2 : AllLt y t2) by (apply SortedE_head_all; auto).
    assert (Hcomp : comparable x y) by (apply Hc; simpl; auto).
    assert (Hc' : forall a b, In a t1 -> In b (y :: t2) -> comparable a b)
      by (intros a b Ha Hb; apply Hc; simpl; auto).
    assert (Hc'' : forall a b, In a (x :: t1) -> In b t2 -> comparable a b)
      by (intros a b Ha Hb; apply Hc; simpl; auto).
    destruct (entry_lt x y) eqn:E.
    + apply SortedE_intro.
      * apply (AllLt_merge (fuel := fuel) (l1 := t1) (l2 := y :: t2) (x := x)).
        -- cbn [length] in Hle. cbn [length]. lia.
        -- exact Hx1.
        -- intros z [-> | Hz].
           ++ exact E.
           ++ apply entry_lt_trans with (y := y); [exact E | apply Hy2; auto].
      * apply IH.
        -- cbn [length] in Hle. cbn [length]. lia.
        -- exact Hc'.
        -- apply SortedE_tail in H1; auto.
        -- exact H2.
    + assert (Eyx : entry_lt y x = true).
      { destruct (entry_lt y x) eqn:E2; auto.
        exfalso.
        destruct (entry_lt_tot Hcomp) as [Ht | Ht].
        - rewrite Ht in E. discriminate E.
        - rewrite Ht in E2. discriminate E2. }
      apply SortedE_intro.
      * apply (AllLt_merge (fuel := fuel) (l1 := x :: t1) (l2 := t2) (x := y)).
        -- cbn [length] in Hle. cbn [length]. lia.
        -- intros z [-> | Hz].
           ++ exact Eyx.
           ++ apply entry_lt_trans with (y := x); [exact Eyx | apply Hx1; auto].
        -- exact Hy2.
      * apply IH.
        -- cbn [length] in Hle. cbn [length]. lia.
        -- exact Hc''.
        -- exact H1.
        -- apply SortedE_tail in H2; auto.
Qed.

Lemma merge_e_sorted :
  forall l1 l2,
    (forall x y, In x l1 -> In y l2 -> comparable x y) ->
    SortedE l1 -> SortedE l2 -> SortedE (merge_e l1 l2).
Proof.
  intros. apply merge_fuel_sorted; auto; lia.
Qed.

(** ** Reading-level helpers

    [can_emit] in [Merge/Exec.v] is stated over readings; [Safety.v] needs to
    turn those boolean premises into propositional statements about entry
    order, and to know that a strictly increasing per-channel stream yields a
    sorted list of tagged entries. *)

(** A progress watermark at [w] for channel [d] orders a reading of the other
    channel against every *future* reading of [d]: a reading at [t <= w] is
    below all [d]-readings at [w] or later.  The A/B tie rule is built in. *)
Lemma entry_lt_A_of_le_B : forall r s,
  r_ts r <= r_ts s -> entry_lt (A, r) (B, s) = true.
Proof.
  intros r s H. rewrite entry_lt_A_B. apply Nat.leb_le; auto.
Qed.

Lemma entry_lt_B_of_lt_A : forall r s,
  r_ts r < r_ts s -> entry_lt (B, r) (A, s) = true.
Proof.
  intros r s H. rewrite entry_lt_B_A. apply Nat.ltb_lt; auto.
Qed.

Lemma entry_lt_B_of_le_B : forall r s,
  r_ts r <= r_ts s -> entry_lt (B, r) (B, s) = true \/ r_ts r = r_ts s.
Proof.
  intros r s H. destruct (Nat.ltb (r_ts r) (r_ts s)) eqn:E.
  - left. rewrite entry_lt_B_B. exact E.
  - right. apply Nat.ltb_ge in E. lia.
Qed.

Fixpoint SortedR (l : list Reading) : Prop :=
  match l with
  | [] => True
  | [_] => True
  | r :: ((s :: _) as t) => r_ts r < r_ts s /\ SortedR t
  end.

Lemma SortedR_tail : forall r s t, SortedR (r :: s :: t) -> SortedR (s :: t).
Proof. intros r s t H. apply H. Qed.

(** A strictly increasing per-channel buffer yields sorted tagged entries. *)
Lemma sorted_same_chan : forall c l,
  SortedR l -> SortedE (map (fun r => (c, r)) l).
Proof.
  intros c l.
  induction l as [|r t IH]; intros H.
  - exact I.
  - destruct t as [|s t'].
    + exact I.
    + simpl in H. destruct H as [Hrs Hst]. split.
      * unfold entry_lt. cbn [fst snd].
        destruct (Nat.compare (r_ts r) (r_ts s)) eqn:E.
        -- apply Nat.compare_eq_iff in E; lia.
        -- reflexivity.
        -- apply Nat.compare_gt_iff in E; lia.
      * destruct t' as [|u t''].
        -- exact I.
        -- apply IH. simpl in Hst. exact Hst.
Qed.

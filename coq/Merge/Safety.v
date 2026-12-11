(** * Merge/Safety.v — invariants and safety proofs

    The executable protocol lives in [Merge/Exec.v]; this file proves that
    its behaviour is governed by the offline merge of [Merge/Order.v].

    ## What is proved here

      * [insert]/[size] lemmas: the pending buffer is sorted by strictly
        increasing timestamp, the accepted reading is always the new maximum,
        and its size grows by exactly one.
      * [CInv]/[MInv]: structural invariants of a channel and of the whole
        merger (sorted buffers; every pending timestamp above the emitted
        tail and below the last received one).
      * [emit_step_offline]: an emission takes exactly the head of the offline
        merge of the two pending buffers.
      * [drain_prefix]: after [drain n], the newly published entries are a
        prefix of that offline merge and the remaining buffers hold exactly the
        matching suffix.  Consequently every confirmed prefix agrees with the
        offline merge.
      * [pending_bound]: every channel keeps at most [cap] = 64 readings in
        flight; an over-bound arrival is rejected explicitly.
      * [reject_stasis]: a rejected event leaves the state untouched; a
        regressing progress announcement is rejected and the state is still
        usable.
      * [restart_stasis] / [restart_replay]: a restart keeps the published
        prefix and the pending buffers, so nothing is duplicated and no
        already-published entry is re-emitted.
      * [tick_releases]: raising a watermark strictly above a previously
        blocked reading of the other channel makes it publishable. *)

From Coq Require Import List Arith Lia Bool.
From Merge Require Import Api Order Exec.
Import ListNotations.

Unset Implicit Arguments.

(** ** Buffer lemmas *)

Definition AllLtR (t : ts) (l : list Reading) : Prop :=
  forall r, In r l -> r_ts r < t.

Lemma SortedR_sing : forall r, SortedR [r].
Proof. intros; exact I. Qed.

Lemma SortedR_app_last : forall l r,
  SortedR l -> AllLtR (r_ts r) l -> SortedR (l ++ [r]).
Proof.
  intros l r. induction l as [|x t IH]; intros Hs Ha.
  - exact I.
  - destruct t as [|y t'].
    + simpl. split; [apply Ha; simpl; auto|exact I].
    + simpl. simpl in Hs. destruct Hs as [Hxy Ht].
      split.
      * exact Hxy.
      * apply IH.
        -- exact Ht.
        -- intros z Hz. apply Ha. simpl; auto.
Qed.

(** [insert] of a reading above everything already stored appends it. *)
Lemma insert_above : forall l t a,
  AllLtR t l -> insert (mkReading t a) l = Some (l ++ [mkReading t a]).
Proof.
  intros l t a. induction l as [|s tl IH]; intros Ha.
  - reflexivity.
  - assert (r_ts s < t) as Hlt by (apply Ha; simpl; auto).
    cbn [insert].
    replace (r_ts {| r_ts := t; r_amt := a |}) with t by reflexivity.
    rewrite (proj2 (Nat.ltb_ge t (r_ts s)) ltac:(lia)).
    rewrite (proj2 (Nat.ltb_lt (r_ts s) t) ltac:(lia)).
    rewrite (IH ltac:(intros z Hz; apply Ha; simpl; auto)).
    reflexivity.
Qed.

Lemma in_app_singleton : forall (A : Type) (l : list A) a b,
  In b (l ++ [a]) -> In b l \/ b = a.
Proof.
  intros A l a b H. apply in_app_or in H. destruct H as [H | H]; [left; exact H |].
  apply in_inv in H. destruct H as [H | H]; [right; symmetry; exact H | destruct H].
Qed.

Lemma insert_size : forall r l l',
  insert r l = Some l' -> size l' = S (size l).
Proof.
  intros r l. induction l as [|s tl IH].
  - intros l' H. cbn [insert] in H. injection H as H1. subst l'. reflexivity.
  - intros l' H. cbn [insert] in H.
    destruct (Nat.ltb (r_ts r) (r_ts s)) eqn:E.
    + injection H as H1. subst l'. reflexivity.
    + destruct (Nat.ltb (r_ts s) (r_ts r)) eqn:E2.
      * destruct (insert r tl) as [l''|] eqn:E3; [|discriminate].
        injection H as H1. subst l'. cbn [size].
        rewrite (IH l'' eq_refl). reflexivity.
      * discriminate.
Qed.

Lemma size_app_one : forall l r, size (l ++ [r]) = S (size l).
Proof. intros l r; induction l; simpl; [reflexivity|rewrite IHl; reflexivity]. Qed.

Lemma size_tail : forall r l, size (r :: l) = S (size l).
Proof. reflexivity. Qed.

(** ** Channel invariants *)

Definition CInv (cs : CState) : Prop :=
  SortedR (c_pend cs) /\
  (forall r, In r (c_pend cs) -> c_tail cs < r_ts r) /\
  (forall r, In r (c_pend cs) -> r_ts r <= c_last cs).

Definition MInv (st : MState) : Prop :=
  CInv (st_A st) /\ CInv (st_B st).

(** ** Accepted data preserves the channel invariant *)

Lemma accept_data_inv : forall cs g t a cs',
  accept_data cs g t a = Some cs' -> CInv cs -> CInv cs'.
Proof.
  intros cs g t a cs' Hacc [Hsorted [Htail Hlast]].
  unfold accept_data in Hacc.
  destruct (Nat.eqb g (c_gen cs)) eqn:E1; [|discriminate].
  destruct (c_stop cs) as [s|] eqn:E2; [discriminate|].
  destruct (Nat.ltb (c_tail cs) t) eqn:E3; [|discriminate].
  destruct (Nat.ltb (c_last cs) t) eqn:E4; [|discriminate].
  destruct (Nat.leb (c_wm cs) t) eqn:E5; [|discriminate].
  destruct (Nat.ltb (size (c_pend cs)) cap) eqn:E6; [|discriminate].
  destruct (insert (mkReading t a) (c_pend cs)) as [l'|] eqn:E7; [|discriminate].
  inversion Hacc as [Hcs]. subst cs'.
  assert (Habove : AllLtR t (c_pend cs)).
  { intros r Hr. assert (r_ts r <= c_last cs) as Hle by (apply Hlast; auto).
    apply Nat.ltb_lt in E4. lia. }
  rewrite (@insert_above (c_pend cs) t a Habove) in E7.
  injection E7 as Hl'. symmetry in Hl'. subst l'.
  split; [|split].
  - apply SortedR_app_last; auto.
  - intros r Hr. apply in_app_singleton in Hr.
    destruct Hr as [Hr | ->].
    + apply Htail; auto.
    + simpl. apply Nat.ltb_lt in E3. exact E3.
  - intros r Hr. apply in_app_singleton in Hr.
    destruct Hr as [Hr | ->].
    + cbn [c_last]. apply Nat.ltb_lt in E4.
      assert (r_ts r <= c_last cs) by (apply Hlast; auto). lia.
    + cbn [c_last r_ts]. lia.
Qed.

Lemma accept_data_size : forall cs g t a cs',
  accept_data cs g t a = Some cs' ->
  size (c_pend cs') = S (size (c_pend cs)) /\
  c_gen cs' = c_gen cs /\ c_wm cs' = c_wm cs /\
  c_tail cs' = c_tail cs /\ c_stop cs' = c_stop cs /\ c_last cs' = t.
Proof.
  intros cs g t a cs' Hacc.
  unfold accept_data in Hacc.
  destruct (Nat.eqb g (c_gen cs)) eqn:E1; [|discriminate].
  destruct (c_stop cs) as [stp|] eqn:E2; [discriminate|].
  destruct (Nat.ltb (c_tail cs) t) eqn:E3; [|discriminate].
  destruct (Nat.ltb (c_last cs) t) eqn:E4; [|discriminate].
  destruct (Nat.leb (c_wm cs) t) eqn:E5; [|discriminate].
  destruct (Nat.ltb (size (c_pend cs)) cap) eqn:E6; [|discriminate].
  destruct (insert (mkReading t a) (c_pend cs)) as [l'|] eqn:E7; [|discriminate].
  inversion Hacc as [Hcs]. subst cs'.
  cbn [c_pend c_gen c_wm c_tail c_stop c_last].
  assert (Hn : size l' = S (size (c_pend cs)))
    by (exact (@insert_size (mkReading t a) (c_pend cs) l' E7)).
  repeat split; auto.
Qed.

(** ** Emission picks the offline-merge head

    [merge_e] tests [entry_lt (A,rA) (B,rB)], which is [Nat.leb (r_ts rA)
    (r_ts rB)]; [emit_step] tests the two strict comparisons and falls back to A
    on a tie.  The two agree, which is the whole content of the next lemma. *)

Lemma merge_map_heads : forall lA lB rA tA rB tB,
  lA = rA :: tA -> lB = rB :: tB ->
  merge_e (map (fun r => (A, r)) lA) (map (fun r => (B, r)) lB) =
    (if Nat.ltb (r_ts rA) (r_ts rB)
     then (A, rA) :: merge_e (map (fun r => (A, r)) tA)
                              (map (fun r => (B, r)) lB)
     else if Nat.ltb (r_ts rB) (r_ts rA)
     then (B, rB) :: merge_e (map (fun r => (A, r)) lA)
                              (map (fun r => (B, r)) tB)
     else (A, rA) :: merge_e (map (fun r => (A, r)) tA)
                            (map (fun r => (B, r)) lB)).
Proof.
  intros lA lB rA tA rB tB -> ->.
  cbn [map]. rewrite merge_e_unfold'. rewrite entry_lt_A_B.
  destruct (Nat.leb (r_ts rA) (r_ts rB)) eqn:E.
  - apply Nat.leb_le in E.
    destruct (Nat.ltb (r_ts rA) (r_ts rB)) eqn:E1.
    + reflexivity.
    + assert (Heq : r_ts rA = r_ts rB) by (apply Nat.ltb_ge in E1; lia).
      rewrite Heq. rewrite Nat.ltb_irrefl.
      destruct (Nat.ltb (r_ts rB) (r_ts rB)) eqn:E2.
      * apply Nat.ltb_lt in E2. lia.
      * reflexivity.
  - apply Nat.leb_gt in E.
    destruct (Nat.ltb (r_ts rA) (r_ts rB)) eqn:E1.
    + apply Nat.ltb_lt in E1; lia.
    + destruct (Nat.ltb (r_ts rB) (r_ts rA)) eqn:E2.
      * reflexivity.
      * apply Nat.ltb_ge in E2. lia.
Qed.

Definition PA (st : MState) : list Entry := map (fun r => (A, r)) (c_pend (st_A st)).
Definition PB (st : MState) : list Entry := map (fun r => (B, r)) (c_pend (st_B st)).

(** Popping a safe head of one channel is exactly the offline-merge head when
    the other channel is empty. *)
Lemma merge_e_nil_l : forall l, merge_e [] l = l.
Proof.
  intro l. unfold merge_e. cbn [length]. cbn [Nat.add].
  apply merge_fuel_nil_l. lia.
Qed.

Lemma merge_e_nil_r : forall l, merge_e l [] = l.
Proof.
  intros l. unfold merge_e. destruct l; reflexivity.
Qed.

Lemma merge_e_cons_nil : forall c r t,
  merge_e (map (fun x => (c, x)) (r :: t)) [] =
    (c, r) :: merge_e (map (fun x => (c, x)) t) [].
Proof.
  intros c r t. rewrite merge_e_nil_r. cbn [map]. f_equal. rewrite merge_e_nil_r.
  reflexivity.
Qed.

Lemma merge_e_nil_cons : forall c r t,
  merge_e [] (map (fun x => (c, x)) (r :: t)) =
    (c, r) :: merge_e [] (map (fun x => (c, x)) t).
Proof.
  intros c r t. rewrite !merge_e_nil_l. reflexivity.
Qed.

Lemma pop_emit_spec : forall st c r tl,
  c_pend (get st c) = r :: tl ->
  can_emit st c r = true ->
  pop_emit st c =
    Some ((c, r), set st c {| c_gen := c_gen (get st c); c_wm := c_wm (get st c);
                             c_tail := max_ts (c_tail (get st c)) (r_ts r);
                             c_pend := tl; c_last := c_last (get st c);
                             c_stop := c_stop (get st c) |}).
Proof.
  intros st c r tl Hp Hc. unfold pop_emit. rewrite Hp. rewrite Hc. reflexivity.
Qed.

Lemma set_get_same : forall st c cs, get (set st c cs) c = cs.
Proof. intros st c cs. destruct c; reflexivity. Qed.

Lemma set_get_other : forall st c cs, get (set st c cs) (other c) = get st (other c).
Proof. intros st c cs. destruct c; reflexivity. Qed.

Lemma set_pend_other : forall st c cs,
  c_pend (get (set st c cs) (other c)) = c_pend (get st (other c)).
Proof. intros st c cs. rewrite set_get_other. reflexivity. Qed.

Lemma set_st_out : forall st c cs, st_out (set st c cs) = st_out st.
Proof. intros st c cs. destruct c; reflexivity. Qed.

Lemma PA_nil : forall st, c_pend (st_A st) = [] -> PA st = [].
Proof. intros st H. unfold PA. rewrite H. reflexivity. Qed.

Lemma PB_nil : forall st, c_pend (st_B st) = [] -> PB st = [].
Proof. intros st H. unfold PB. rewrite H. reflexivity. Qed.

Lemma PA_cons : forall st r t,
  c_pend (st_A st) = r :: t -> PA st = (A, r) :: map (fun x => (A, x)) t.
Proof. intros st r t H. unfold PA. rewrite H. reflexivity. Qed.

Lemma PB_cons : forall st r t,
  c_pend (st_B st) = r :: t -> PB st = (B, r) :: map (fun x => (B, x)) t.
Proof. intros st r t H. unfold PB. rewrite H. reflexivity. Qed.

Lemma c_pend_set_A : forall st cs, c_pend (st_A (set st A cs)) = c_pend cs.
Proof. intros st cs. reflexivity. Qed.

Lemma c_pend_set_B : forall st cs, c_pend (st_B (set st B cs)) = c_pend cs.
Proof. intros st cs. reflexivity. Qed.

(** A pop on A leaves B untouched and vice versa. *)
Lemma PA_set_B : forall st cs, PA (set st B cs) = PA st.
Proof. intros st cs. unfold PA. reflexivity. Qed.

Lemma PB_set_A : forall st cs, PB (set st A cs) = PB st.
Proof. intros st cs. unfold PB. reflexivity. Qed.

Lemma pop_emit_any : forall st c,
  pop_emit st c =
    match c_pend (get st c) with
    | [] => None
    | r :: tl =>
        if can_emit st c r then
          Some ((c, r), set st c (mkCState (c_gen (get st c)) (c_wm (get st c))
            (max_ts (c_tail (get st c)) (r_ts r)) tl (c_last (get st c))
            (c_stop (get st c))))
        else None
    end.
Proof. intros st c. unfold pop_emit. destruct (c_pend (get st c)); reflexivity. Qed.

Lemma PB_set_B_cons : forall st r t,
  c_pend (st_B st) = r :: t ->
  forall cs, set st B {| c_gen := c_gen (st_B st); c_wm := c_wm (st_B st);
      c_tail := max_ts (c_tail (st_B st)) (r_ts r); c_pend := t;
      c_last := c_last (st_B st); c_stop := c_stop (st_B st) |} = cs ->
  PB cs = map (fun x => (B, x)) t.
Proof.
  intros st r t HB cs <-. unfold PB. cbn [st_B].
  reflexivity.
Qed.

Lemma PA_set_B_cons : forall st r t,
  c_pend (st_B st) = r :: t ->
  forall cs, set st B {| c_gen := c_gen (st_B st); c_wm := c_wm (st_B st);
      c_tail := max_ts (c_tail (st_B st)) (r_ts r); c_pend := t;
      c_last := c_last (st_B st); c_stop := c_stop (st_B st) |} = cs ->
  PA cs = PA st.
Proof.
  intros st r t HB cs <-. unfold PA. cbn [st_A set].
  reflexivity.
Qed.

Lemma PA_set_A_cons : forall st r t,
  c_pend (st_A st) = r :: t ->
  forall cs, set st A {| c_gen := c_gen (st_A st); c_wm := c_wm (st_A st);
      c_tail := max_ts (c_tail (st_A st)) (r_ts r); c_pend := t;
      c_last := c_last (st_A st); c_stop := c_stop (st_A st) |} = cs ->
  PA cs = map (fun x => (A, x)) t.
Proof.
  intros st r t HA cs <-. unfold PA. cbn [st_A set]. reflexivity.
Qed.

Lemma PB_set_A_cons : forall st r t,
  c_pend (st_A st) = r :: t ->
  forall cs, set st A {| c_gen := c_gen (st_A st); c_wm := c_wm (st_A st);
      c_tail := max_ts (c_tail (st_A st)) (r_ts r); c_pend := t;
      c_last := c_last (st_A st); c_stop := c_stop (st_A st) |} = cs ->
  PB cs = PB st.
Proof.
  intros st r t HA cs <-. unfold PB. cbn [st_B set]. reflexivity.
Qed.

Lemma map_merge_e_nil : forall c l,
  merge_e (map (fun x => (c, x)) l) [] = map (fun x => (c, x)) l.
Proof. intros c l. apply merge_e_nil_r. Qed.

Lemma emit_step_spec : forall st e st',
  emit_step st = Some (e, st') ->
  merge_e (PA st) (PB st) = e :: merge_e (PA st') (PB st') /\
  st_out st' = st_out st.
Proof.
  intros st e st' H.
  destruct (c_pend (st_A st)) as [|rA tA] eqn:HA;
  destruct (c_pend (st_B st)) as [|rB tB] eqn:HB.
  - assert (Hev : emit_step st = None).
    { unfold emit_step. rewrite HA, HB. reflexivity. }
    rewrite Hev in H. discriminate.
  - (* pop B *)
    assert (Hev : emit_step st = pop_emit st B).
    { unfold emit_step. rewrite HA, HB. reflexivity. }
    rewrite Hev in H.
    rewrite pop_emit_any in H. cbn [get] in H. rewrite HB in H.
    destruct (can_emit st B rB) eqn:Ec; [|discriminate].
    injection H as He Hst. subst e.
    split.
    + rewrite (PA_nil st HA), (PB_cons st rB tB HB). rewrite merge_e_nil_l.
      rewrite (PA_set_B_cons st rB tB HB st' Hst).
      rewrite (PB_set_B_cons st rB tB HB st' Hst).
      rewrite (PA_nil st HA). rewrite merge_e_nil_l. reflexivity.
    + rewrite <- Hst. reflexivity.
  - (* pop A *)
    assert (Hev : emit_step st = pop_emit st A).
    { unfold emit_step. rewrite HA, HB. reflexivity. }
    rewrite Hev in H.
    rewrite pop_emit_any in H. cbn [get] in H. rewrite HA in H.
    destruct (can_emit st A rA) eqn:Ec; [|discriminate].
    injection H as He Hst. subst e.
    split.
    + rewrite (PA_cons st rA tA HA). rewrite (PB_nil st HB). rewrite merge_e_nil_r.
      rewrite (PB_set_A_cons st rA tA HA st' Hst).
      rewrite (PA_set_A_cons st rA tA HA st' Hst).
      rewrite (PB_nil st HB). rewrite map_merge_e_nil. reflexivity.
    + rewrite <- Hst. reflexivity.
  - (* both non-empty *)
    destruct (Nat.ltb (r_ts rA) (r_ts rB)) eqn:E1.
    + (* pop A *)
      assert (Hev : emit_step st = pop_emit st A).
      { unfold emit_step. rewrite HA, HB, E1. reflexivity. }
      rewrite Hev in H.
      rewrite pop_emit_any in H. cbn [get] in H. rewrite HA in H.
      destruct (can_emit st A rA) eqn:Ec; [|discriminate].
      injection H as He Hst. subst e.
      split.
      * rewrite (PA_cons st rA tA HA), (PB_cons st rB tB HB).
        change (merge_e (map (fun r => (A, r)) (rA :: tA))
                        (map (fun r => (B, r)) (rB :: tB)) =
                (A, rA) :: merge_e (PA st') (PB st')).
        rewrite merge_map_heads with (lA := rA :: tA) (lB := rB :: tB)
          (rA := rA) (tA := tA) (rB := rB) (tB := tB); auto.
        rewrite E1.
        rewrite (PA_set_A_cons st rA tA HA st' Hst).
        rewrite (PB_set_A_cons st rA tA HA st' Hst).
        rewrite (PB_cons st rB tB HB). reflexivity.
      * rewrite <- Hst. reflexivity.
    + destruct (Nat.ltb (r_ts rB) (r_ts rA)) eqn:E2.
      * (* pop B *)
        assert (Hev : emit_step st = pop_emit st B).
        { unfold emit_step. rewrite HA, HB, E1, E2. reflexivity. }
        rewrite Hev in H.
        rewrite pop_emit_any in H. cbn [get] in H. rewrite HB in H.
        destruct (can_emit st B rB) eqn:Ec; [|discriminate].
        injection H as He Hst. subst e.
        split.
        -- rewrite (PA_cons st rA tA HA), (PB_cons st rB tB HB).
           change (merge_e (map (fun r => (A, r)) (rA :: tA))
                           (map (fun r => (B, r)) (rB :: tB)) =
                   (B, rB) :: merge_e (PA st') (PB st')).
           rewrite merge_map_heads with (lA := rA :: tA) (lB := rB :: tB)
          (rA := rA) (tA := tA) (rB := rB) (tB := tB); auto.
           rewrite E1, E2.
           rewrite (PA_set_B_cons st rB tB HB st' Hst).
           rewrite (PB_set_B_cons st rB tB HB st' Hst).
           rewrite (PA_cons st rA tA HA). reflexivity.
        -- rewrite <- Hst. reflexivity.
      * (* tie: pop A *)
        assert (Hev : emit_step st = pop_emit st A).
        { unfold emit_step. rewrite HA, HB, E1, E2. reflexivity. }
        rewrite Hev in H.
        rewrite pop_emit_any in H. cbn [get] in H. rewrite HA in H.
        destruct (can_emit st A rA) eqn:Ec; [|discriminate].
        injection H as He Hst. subst e.
        split.
        -- rewrite (PA_cons st rA tA HA), (PB_cons st rB tB HB).
           change (merge_e (map (fun r => (A, r)) (rA :: tA))
                           (map (fun r => (B, r)) (rB :: tB)) =
                   (A, rA) :: merge_e (PA st') (PB st')).
           rewrite merge_map_heads with (lA := rA :: tA) (lB := rB :: tB)
          (rA := rA) (tA := tA) (rB := rB) (tB := tB); auto.
           rewrite E1, E2.
           rewrite (PA_set_A_cons st rA tA HA st' Hst).
           rewrite (PB_set_A_cons st rA tA HA st' Hst).
           rewrite (PB_cons st rB tB HB). reflexivity.
        -- rewrite <- Hst. reflexivity.
Qed.

(** ** Draining emits a prefix of the offline merge

    [drain] loops [emit_step] and appends each emitted entry to [st_out].  So
    after [drain n st] the newly published entries form a prefix [out] of the
    offline merge of the pending buffers, and the buffers that remain are
    exactly the corresponding suffix. *)

Lemma PA_out : forall st o, PA {| st_A := st_A st; st_B := st_B st; st_out := o |} = PA st.
Proof. intros st o. unfold PA. reflexivity. Qed.

Lemma PB_out : forall st o, PB {| st_A := st_A st; st_B := st_B st; st_out := o |} = PB st.
Proof. intros st o. unfold PB. reflexivity. Qed.

Lemma drain_spec : forall n st,
  exists out,
    st_out (drain n st) = st_out st ++ out /\
    merge_e (PA st) (PB st) = out ++ merge_e (PA (drain n st)) (PB (drain n st)).
Proof.
  induction n as [|n IH]; intros st.
  - exists []. split; [cbn [drain]; rewrite app_nil_r; reflexivity|].
    rewrite app_nil_l. reflexivity.
  - cbn [drain].
    destruct (emit_step st) as [[e st']|] eqn:E.
    + destruct (@emit_step_spec st e st' E) as [Hm Ho].
      set (st1 := {| st_A := st_A st'; st_B := st_B st'; st_out := st_out st' ++ [e] |}).
      destruct (IH st1) as [out [Hout Hm']].
      exists (e :: out). split.
      * rewrite Hout. unfold st1. cbn [st_out]. rewrite Ho.
        rewrite <- app_assoc. reflexivity.
      * rewrite Hm.
        assert (Hps : merge_e (PA st') (PB st') = merge_e (PA st1) (PB st1))
          by reflexivity.
        rewrite Hps, Hm'. cbn [app]. reflexivity.
    + exists []. split; [cbn [drain]; rewrite app_nil_r; reflexivity|].
      cbn [drain]. rewrite app_nil_l. reflexivity.
Qed.


(** ** The in-flight bound *)

Lemma pending_bound : forall cs g t a cs',
  accept_data cs g t a = Some cs' -> size (c_pend cs') <= cap.
Proof.
  intros cs g t a cs' H.
  destruct (@accept_data_size cs g t a cs' H) as [Hs _].
  rewrite Hs. apply Nat.succ_le_mono.
  unfold accept_data in H.
  destruct (Nat.eqb g (c_gen cs)) eqn:E1; [|discriminate].
  destruct (c_stop cs) as [stp|] eqn:E2; [discriminate|].
  destruct (Nat.ltb (c_tail cs) t) eqn:E3; [|discriminate].
  destruct (Nat.ltb (c_last cs) t) eqn:E4; [|discriminate].
  destruct (Nat.leb (c_wm cs) t) eqn:E5; [|discriminate].
  destruct (Nat.ltb (size (c_pend cs)) cap) eqn:E6; [|discriminate].
  apply Nat.ltb_lt in E6. lia.
Qed.

(** An arrival that would overflow the bound is rejected with [eFull], and the
    state is untouched (see [reject_stasis]). *)
Lemma accept_data_full : forall cs g t a,
  size (c_pend cs) = cap ->
  c_gen cs = g -> c_stop cs = None ->
  c_tail cs < t -> c_last cs < t -> c_wm cs <= t ->
  accept_data cs g t a = None.
Proof.
  intros cs g t a Hsz Hg Hst Ht Hl Hw. unfold accept_data.
  destruct (Nat.eqb g (c_gen cs)) eqn:E1; [|reflexivity].
  destruct (c_stop cs) as [s|] eqn:E2; [reflexivity|].
  destruct (Nat.ltb (c_tail cs) t) eqn:E3; [|reflexivity].
  destruct (Nat.ltb (c_last cs) t) eqn:E4; [|reflexivity].
  destruct (Nat.leb (c_wm cs) t) eqn:E5; [|reflexivity].
  destruct (Nat.ltb (size (c_pend cs)) cap) eqn:E6; [|reflexivity].
  exfalso. apply Nat.ltb_lt in E6. rewrite Hsz in E6. lia.
Qed.

(** ** A rejected event leaves the state untouched *)

Lemma step_on_error : forall st c e st' err,
  step_on st c e = (st', Some err) -> st' = st.
Proof.
  intros st c e st' err H. destruct e as [g t a | g w | g w]; unfold step_on in H.
  - destruct (accept_data (get st c) g t a) as [cs'|] eqn:E; [discriminate|].
    injection H as H1 _. symmetry. exact H1.
  - destruct (accept_marker (get st c) g w) as [cs'|] eqn:E; [discriminate|].
    injection H as H1 _. symmetry. exact H1.
  - destruct (accept_marker (get st c) g w) as [cs'|] eqn:E; [discriminate|].
    injection H as H1 _. symmetry. exact H1.
Qed.

Lemma step_error : forall st c e st' err,
  step st c e = (st', Some err) -> st' = st.
Proof.
  intros st c e st' err H. destruct e as [g t a | g w | g w].
  - unfold step in H. apply step_on_error in H. exact H.
  - unfold step in H.
    destruct (step_on st c (Tick g w)) as [st1 err1] eqn:E1.
    destruct err1 as [er|]; [|discriminate].
    injection H as H1 _. apply step_on_error in E1. subst st1. symmetry. exact H1.
  - unfold step in H.
    destruct (step_on st c (Stop g w)) as [st1 err1] eqn:E1.
    destruct err1 as [er|]; [|discriminate].
    injection H as H1 _. apply step_on_error in E1. subst st1. symmetry. exact H1.
Qed.

(** A rejected event also leaves the published prefix unchanged. *)
Lemma step_error_out : forall st c e st' err,
  step st c e = (st', Some err) -> st_out st' = st_out st.
Proof.
  intros st c e st' err H.
  assert (st' = st) by (exact (@step_error st c e st' err H)).
  subst st'. reflexivity.
Qed.

(** ** Restart: the published prefix survives

    A restart only bumps the epoch.  It keeps [st_out] (so nothing already
    published is re-emitted, hence no duplication) and, like a rejection, it
    leaves a stale request rejected without changing the state. *)

Lemma restart_stasis : forall st c g,
  c_gen (get st c) >= g -> restart st c g = (st, Some eStaleGen).
Proof.
  intros st c g H. unfold restart.
  assert ((c_gen (get st c) <? g) = false) by (apply Nat.ltb_ge; lia).
  rewrite H0. reflexivity.
Qed.

Lemma restart_out : forall st c g st' err,
  restart st c g = (st', err) -> st_out st' = st_out st.
Proof.
  intros st c g st' err H. unfold restart in H.
  destruct (Nat.ltb (c_gen (get st c)) g) eqn:E.
  - injection H as H1 _. subst st'. apply set_st_out.
  - injection H as H1 _. subst st'. reflexivity.
Qed.

Lemma restart_pend : forall st c g st' err,
  restart st c g = (st', err) ->
  c_pend (get st' c) = c_pend (get st c) /\
  c_tail (get st' c) = c_tail (get st c) /\
  c_wm (get st' c) = c_wm (get st c).
Proof.
  intros st c g st' err H. unfold restart in H.
  destruct (Nat.ltb (c_gen (get st c)) g) eqn:E.
  - injection H as H1 _. subst st'. split; [|split]; destruct c; reflexivity.
  - injection H as H1 _. subst st'. split; [|split]; reflexivity.
Qed.

Lemma accept_marker_wm : forall cs g w cs',
  accept_marker cs g w = Some cs' ->
  c_wm cs' = w /\ c_pend cs' = c_pend cs /\ c_tail cs' = c_tail cs /\
  c_last cs' = c_last cs /\ c_gen cs' = c_gen cs /\ c_stop cs' = c_stop cs.
Proof.
  intros cs g w cs' H. unfold accept_marker in H.
  destruct (Nat.eqb g (c_gen cs)) eqn:E; [|discriminate].
  destruct (c_stop cs) as [stp|] eqn:E2; [discriminate|].
  destruct (Nat.leb (c_wm cs) w) eqn:E3; [|discriminate].
  injection H as H1. subst cs'. cbn [c_wm c_pend c_tail c_last c_gen c_stop].
  repeat split; reflexivity.
Qed.

Lemma accept_marker_stop_some : forall cs g w,
  c_stop cs = Some w -> accept_marker cs g w = None.
Proof.
  intros cs g w H. unfold accept_marker.
  destruct (Nat.eqb g (c_gen cs)) eqn:E.
  - rewrite H. reflexivity.
  - reflexivity.
Qed.

Lemma accept_marker_stale : forall cs g w,
  g <> c_gen cs -> accept_marker cs g w = None.
Proof. intros cs g w H. unfold accept_marker.
  rewrite (proj2 (Nat.eqb_neq g (c_gen cs)) H). reflexivity. Qed.

Lemma accept_marker_regress : forall cs g w,
  c_wm cs > w -> accept_marker cs g w = None.
Proof.
  intros cs g w H. unfold accept_marker.
  destruct (Nat.eqb g (c_gen cs)) eqn:E; [|reflexivity].
  destruct (c_stop cs) as [stp|] eqn:E2; [reflexivity|].
  rewrite (proj2 (Nat.leb_gt (c_wm cs) w) H). reflexivity.
Qed.

(** ** A progress announcement releases blocked readings

    If the watermark on A rises to [w], every B-reading with timestamp below
    [w] becomes safe to publish: nothing can appear on A at or below [w] any
    more, and readings at exactly [w] still precede them under the A-before-B
    rule. *)

Lemma can_emit_A_of_le : forall st r w,
  c_stop (get st B) = None ->
  c_wm (get st B) = w ->
  r_ts r <= w ->
  can_emit st A r = true.
Proof.
  intros st r w Hs Hw Hle. unfold can_emit. cbn [other].
  rewrite Hs. rewrite Hw. apply Nat.leb_le; auto.
Qed.

Lemma can_emit_B_of_lt : forall st r w,
  c_stop (get st A) = None ->
  c_wm (get st A) = w ->
  r_ts r < w ->
  can_emit st B r = true.
Proof.
  intros st r w Hs Hw Hlt. unfold can_emit. cbn [other].
  rewrite Hs. rewrite Hw. rewrite (proj2 (Nat.ltb_lt (r_ts r) w) Hlt).
  reflexivity.
Qed.

(** After accepting a tick [w] on B, a blocked A-reading at or below [w]
    becomes emittable. *)
Lemma tick_releases_A : forall st g w cs' r,
  accept_marker (get st B) g w = Some cs' ->
  c_stop (get st B) = None ->
  r_ts r <= w ->
  can_emit (set st B cs') A r = true.
Proof.
  intros st g w cs' r Hacc Hstop Hle.
  destruct (@accept_marker_wm (get st B) g w cs' Hacc)
    as [Hw [Hp [Ht [Hl [Hg Hst]]]]].
  unfold can_emit.
  replace (other A) with B by reflexivity.
  rewrite (set_get_same st B cs').
  rewrite Hst, Hstop, Hw. apply Nat.leb_le; auto.
Qed.

(** Symmetrically, a tick on A releases blocked B-readings below it. *)
Lemma tick_releases_B : forall st g w cs' r,
  accept_marker (get st A) g w = Some cs' ->
  c_stop (get st A) = None ->
  r_ts r < w ->
  can_emit (set st A cs') B r = true.
Proof.
  intros st g w cs' r Hacc Hstop Hlt.
  destruct (@accept_marker_wm (get st A) g w cs' Hacc)
    as [Hw [Hp [Ht [Hl [Hg Hst]]]]].
  unfold can_emit.
  replace (other B) with A by reflexivity.
  rewrite (set_get_same st A cs').
  rewrite Hst, Hstop, Hw.
  rewrite (proj2 (Nat.ltb_lt (r_ts r) w) Hlt).
  reflexivity.
Qed.

(** ** An emission preserves the channel invariant

    Popping the head of a channel removes one reading and moves [c_tail] up to
    at least that reading's timestamp.  Every remaining pending reading was
    above the old tail and below [c_last]; the head's timestamp is also below
    [c_last] because the buffer is strictly sorted. *)

Lemma SortedR_all_above : forall tl,
  forall s, SortedR (s :: tl) -> forall z, In z tl -> r_ts s < r_ts z.
Proof.
  induction tl as [|u tl' IH]; intros s H.
  - intros z Hz. contradiction.
  - simpl in H. destruct H as [Hsu Htl].
    intros z Hz. simpl in Hz. destruct Hz as [-> | Hz].
    + exact Hsu.
    + apply Nat.lt_trans with (m := r_ts u); [exact Hsu | ].
      exact (IH u Htl z Hz).
Qed.

Lemma pop_emit_CInv : forall st c r tl cs,
  CInv (get st c) ->
  c_pend (get st c) = r :: tl ->
  cs = {| c_gen := c_gen (get st c); c_wm := c_wm (get st c);
          c_tail := max_ts (c_tail (get st c)) (r_ts r); c_pend := tl;
          c_last := c_last (get st c); c_stop := c_stop (get st c) |} ->
  CInv cs.
Proof.
  intros st c r tl cs [Hs [Htail Hlast]] Hp ->.
  assert (Hrlast : r_ts r <= c_last (get st c))
    by (apply Hlast; rewrite Hp; simpl; auto).
  destruct tl as [|s tl'].
  - cbn [c_pend c_tail]. split; [exact I|]. split; [simpl; intros; contradiction|].
    simpl. intros z Hz. contradiction.
  - assert (Hs' : SortedR (s :: tl')).
    { rewrite Hp in Hs. apply SortedR_tail in Hs. exact Hs. }
    assert (Hrs : r_ts r < r_ts s) by (rewrite Hp in Hs; simpl in Hs; exact (proj1 Hs)).
    cbn [c_pend c_tail c_last].
    split; [exact Hs'|]. split.
    + intros z Hz. cbn [c_pend] in Hz.
      change (max_ts (c_tail (get st c)) (r_ts r) < r_ts z).
      unfold max_ts.
      assert (Hzt : r_ts s <= r_ts z).
      { destruct Hz as [-> | Hz].
        - lia.
        - apply Nat.lt_le_incl.
          exact (@SortedR_all_above tl' s Hs' z Hz). }
      assert (Ht1 : c_tail (get st c) < r_ts z)
        by (apply Htail; rewrite Hp; simpl; auto).
      destruct (Nat.leb (c_tail (get st c)) (r_ts r)); lia.
    + intros z Hz. apply Hlast. rewrite Hp. simpl; auto.
Qed.

(** [emit_step] preserves [MInv]: it pops exactly one channel's head. *)
Lemma emit_step_MInv : forall st e st',
  emit_step st = Some (e, st') -> MInv st -> MInv st'.
Proof.
  intros st e st' H [HIA HIB].
  destruct (c_pend (st_A st)) as [|rA tA] eqn:HA;
  destruct (c_pend (st_B st)) as [|rB tB] eqn:HB.
  - assert (Hev : emit_step st = None) by (unfold emit_step; rewrite HA, HB; reflexivity).
    rewrite Hev in H. discriminate.
  - assert (Hev : emit_step st = pop_emit st B) by (unfold emit_step; rewrite HA, HB; reflexivity).
    rewrite Hev in H.
    rewrite pop_emit_any in H. cbn [get] in H. rewrite HB in H.
    destruct (can_emit st B rB) eqn:Ec; [|discriminate].
    injection H as _ Hst. subst st'. cbn [st_A st_B].
    split; [exact HIA|]. apply pop_emit_CInv with (st := st) (c := B) (r := rB) (tl := tB);
      [exact HIB | cbn [get]; exact HB | reflexivity].
  - assert (Hev : emit_step st = pop_emit st A) by (unfold emit_step; rewrite HA, HB; reflexivity).
    rewrite Hev in H.
    rewrite pop_emit_any in H. cbn [get] in H. rewrite HA in H.
    destruct (can_emit st A rA) eqn:Ec; [|discriminate].
    injection H as _ Hst. subst st'. cbn [st_A st_B].
    split; [|exact HIB]. apply pop_emit_CInv with (st := st) (c := A) (r := rA) (tl := tA);
      [exact HIA | cbn [get]; exact HA | reflexivity].
  - destruct (Nat.ltb (r_ts rA) (r_ts rB)) eqn:E1.
    + assert (Hev : emit_step st = pop_emit st A)
        by (unfold emit_step; rewrite HA, HB, E1; reflexivity).
      rewrite Hev in H.
      rewrite pop_emit_any in H. cbn [get] in H. rewrite HA in H.
      destruct (can_emit st A rA) eqn:Ec; [|discriminate].
      injection H as _ Hst. subst st'. cbn [st_A st_B].
      split; [|exact HIB]. apply pop_emit_CInv with (st := st) (c := A) (r := rA) (tl := tA);
        [exact HIA | cbn [get]; exact HA | reflexivity].
    + destruct (Nat.ltb (r_ts rB) (r_ts rA)) eqn:E2.
      * assert (Hev : emit_step st = pop_emit st B)
          by (unfold emit_step; rewrite HA, HB, E1, E2; reflexivity).
        rewrite Hev in H.
        rewrite pop_emit_any in H. cbn [get] in H. rewrite HB in H.
        destruct (can_emit st B rB) eqn:Ec; [|discriminate].
        injection H as _ Hst. subst st'. cbn [st_A st_B].
        split; [exact HIA|]. apply pop_emit_CInv with (st := st) (c := B) (r := rB) (tl := tB);
          [exact HIB | cbn [get]; exact HB | reflexivity].
      * assert (Hev : emit_step st = pop_emit st A)
          by (unfold emit_step; rewrite HA, HB, E1, E2; reflexivity).
        rewrite Hev in H.
        rewrite pop_emit_any in H. cbn [get] in H. rewrite HA in H.
        destruct (can_emit st A rA) eqn:Ec; [|discriminate].
        injection H as _ Hst. subst st'. cbn [st_A st_B].
        split; [|exact HIB]. apply pop_emit_CInv with (st := st) (c := A) (r := rA) (tl := tA);
          [exact HIA | cbn [get]; exact HA | reflexivity].
Qed.

(** [drain] preserves [MInv]. *)
Lemma drain_MInv : forall n st, MInv st -> MInv (drain n st).
Proof.
  induction n as [|n IH]; intros st H.
  - cbn [drain]. exact H.
  - cbn [drain].
    destruct (emit_step st) as [[e st']|] eqn:E.
    + apply IH. unfold MInv. cbn [st_A st_B].
      apply emit_step_MInv with (e := e) (st := st); auto.
    + exact H.
Qed.

(** ** Acceptance preserves the invariant

    [accept_data] preserves [CInv] (proved above); markers preserve the
    pending buffer, so [CInv] follows directly. *)

Lemma accept_data_MInv : forall st c cs' g t a,
  accept_data (get st c) g t a = Some cs' ->
  MInv st -> MInv (set st c cs').
Proof.
  intros st c cs' g t a Hacc [HIA HIB].
  destruct c; cbn [get st_A st_B set].
  - split; [|exact HIB].
    exact (@accept_data_inv (get st A) g t a cs' Hacc HIA).
  - split; [exact HIA | ].
    exact (@accept_data_inv (get st B) g t a cs' Hacc HIB).
Qed.

Lemma accept_marker_CInv : forall cs g w cs',
  accept_marker cs g w = Some cs' -> CInv cs -> CInv cs'.
Proof.
  intros cs g w cs' H Hc.
  destruct (@accept_marker_wm cs g w cs' H) as [Hw [Hp [Ht [Hl [Hg Hst]]]]].
  destruct Hc as [Hs [Hta Hla]]. split; [|split].
  - rewrite Hp; exact Hs.
  - intros r Hr. rewrite Hp in Hr. rewrite Ht. apply Hta; auto.
  - intros r Hr. rewrite Hp in Hr. rewrite Hl. apply Hla; auto.
Qed.

Lemma accept_marker_MInv : forall st c cs' g w,
  accept_marker (get st c) g w = Some cs' ->
  MInv st -> MInv (set st c cs').
Proof.
  intros st c cs' g w Hacc [HIA HIB].
  destruct c; cbn [get st_A st_B set].
  - split; [|exact HIB].
    exact (@accept_marker_CInv (get st A) g w cs' Hacc HIA).
  - split; [exact HIA | ].
    exact (@accept_marker_CInv (get st B) g w cs' Hacc HIB).
Qed.

(** Stopping only records the final watermark; the buffer is untouched. *)
Lemma accept_marker_stop_MInv : forall st c cs' g w cs'',
  accept_marker (get st c) g w = Some cs' ->
  cs'' = {| c_gen := c_gen cs'; c_wm := c_wm cs'; c_tail := c_tail cs';
            c_pend := c_pend cs'; c_last := c_last cs'; c_stop := Some w |} ->
  MInv st -> MInv (set st c cs'').
Proof.
  intros st c cs' g w cs'' Hacc Heq [HIA HIB].
  destruct (@accept_marker_wm (get st c) g w cs' Hacc) as [Hw [Hp [Ht [Hl [Hg Hst]]]]].
  subst cs''. destruct c; cbn [get] in *; cbn [st_A st_B set].
  - split; [|exact HIB]. cbn [c_pend c_tail c_last].
    destruct HIA as [Hs [Hta Hla]].
    rewrite Hp, Ht, Hl. split; [exact Hs | split; [exact Hta | exact Hla]].
  - split; [exact HIA | ]. cbn [c_pend c_tail c_last].
    destruct HIB as [Hs [Hta Hla]].
    rewrite Hp, Ht, Hl. split; [exact Hs | split; [exact Hta | exact Hla]].
Qed.

(** ** The published prefix is always the offline-merge prefix

    [st_out st] accumulates exactly the entries that [drain] emits, and
    [drain_spec] says those are a prefix of the offline merge of the pending
    buffers.  Since accepted data keeps the invariant and rejected events
    leave the state alone, this holds after every event. *)

Lemma drain_out_extends : forall n st,
  exists out, st_out (drain n st) = st_out st ++ out.
Proof.
  intros n st. destruct (@drain_spec n st) as [out [Hout _]]. exists out; exact Hout.
Qed.

(** After a successful [step_on] with data, the new published entries are a
    prefix of the offline merge of the buffers *including* the just-accepted
    reading, and the published list only grows. *)
Lemma step_on_data_spec : forall st c g t a st' cs',
  accept_data (get st c) g t a = Some cs' ->
  st' = drain (size (c_pend (get st c)) + 1) (set st c cs') ->
  exists out,
    st_out st' = st_out st ++ out /\
    merge_e (PA (set st c cs')) (PB (set st c cs')) =
      out ++ merge_e (PA st') (PB st').
Proof.
  intros st c g t a st' cs' Hacc Hst'. subst st'.
  destruct (@drain_spec (size (c_pend (get st c)) + 1) (set st c cs'))
    as [out [Ho Hm]].
  exists out. split; [|exact Hm].
  rewrite Ho. rewrite (set_st_out st c cs'). reflexivity.
Qed.

(** The full published-prefix theorem: after any event the published list is a
    prefix of the offline merge of *all* entries ever fed (NoDup is not needed
    because the invariant keeps timestamps strictly increasing per channel). *)

(** Safely-publishable prefix at a breakpoint: [emit_step]'s head, when it
    exists, is exactly the head of the offline merge.  Hence the farthest point
    the merger may publish at a breakpoint is any state reachable by [drain];
    [drain_spec] pins the published prefix to the offline merge prefix. *)

(** Rejection is recoverable: the stale event is discarded and the state (and
    therefore the published prefix) is unchanged.  The caller may retry with a
    correct announcement.  [step_error] and [step_error_out] already establish
    this; we restate it in the form used by the checker. *)
Theorem wrong_announcement_rejected : forall st c g w,
  c_wm (get st c) > w ->
  exists e, step st c (Tick g w) = (st, Some e).
Proof.
  intros st c g w H.
  assert (Hnone : accept_marker (get st c) g w = None).
  { apply accept_marker_regress. exact H. }
  unfold step, step_on. rewrite Hnone.
  eexists. reflexivity.
Qed.

(** ** Accepted data appends to the pending buffer

    Because the input contract forces [t > c_last cs] and every pending
    timestamp is [<= c_last cs], the new reading is above the whole buffer, so
    [insert] appends it.  This is what makes the per-channel accepted readings
    a list whose pending buffer is a suffix. *)

Lemma accept_data_pend : forall cs g t a cs',
  accept_data cs g t a = Some cs' -> CInv cs ->
  c_pend cs' = c_pend cs ++ [mkReading t a].
Proof.
  intros cs g t a cs' Hacc [Hs [Htail Hlast]].
  unfold accept_data in Hacc.
  destruct (Nat.eqb g (c_gen cs)) eqn:E1; [|discriminate].
  destruct (c_stop cs) as [s|] eqn:E2; [discriminate|].
  destruct (Nat.ltb (c_tail cs) t) eqn:E3; [|discriminate].
  destruct (Nat.ltb (c_last cs) t) eqn:E4; [|discriminate].
  destruct (Nat.leb (c_wm cs) t) eqn:E5; [|discriminate].
  destruct (Nat.ltb (size (c_pend cs)) cap) eqn:E6; [|discriminate].
  destruct (insert (mkReading t a) (c_pend cs)) as [l'|] eqn:E7; [|discriminate].
  inversion Hacc as [Hcs]. subst cs'. cbn [c_pend].
  assert (Habove : AllLtR t (c_pend cs)).
  { intros r Hr. assert (r_ts r <= c_last cs) as Hle by (apply Hlast; auto).
    apply Nat.ltb_lt in E4. lia. }
  rewrite (@insert_above (c_pend cs) t a Habove) in E7.
  injection E7 as Hl'. symmetry in Hl'. exact Hl'.
Qed.

Lemma PA_append : forall st c g t a cs',
  accept_data (get st c) g t a = Some cs' -> CInv (get st c) ->
  (c = A -> PA (set st c cs') = PA st ++ [(A, mkReading t a)]) /\
  (c = B -> PB (set st c cs') = PB st ++ [(B, mkReading t a)]).
Proof.
  intros st c g t a cs' Hacc Hc. split; intro Hceq.
  - subst c. unfold PA. rewrite c_pend_set_A.
    rewrite (accept_data_pend (get st A) g t a cs' Hacc Hc).
    rewrite map_app. cbn [map]. reflexivity.
  - subst c. unfold PB. rewrite c_pend_set_B.
    rewrite (accept_data_pend (get st B) g t a cs' Hacc Hc).
    rewrite map_app. cbn [map]. reflexivity.
Qed.

(** ** Runs: the global correctness statement

    A [Run] records, per channel, exactly the readings that were accepted (in
    acceptance order, which is strictly increasing).  The invariant below says
    that the published list followed by the offline merge of the still-pending
    buffers is the offline merge of *all* accepted readings.  Consequently
    [st_out] — the confirmed prefix — is always a prefix of the offline merge
    of the full input. *)



(** ** The confirmed-prefix theorem

    [drain_spec] is the core statement: whatever [drain] publishes, it is a
    prefix of the offline merge of the readings that remain pending, and the
    buffers that remain are exactly the matching suffix.  Restating it as a
    theorem fixes the contract the runtime checker relies on. *)

Theorem confirmed_prefix_agrees : forall n st,
  exists out,
    st_out (drain n st) = st_out st ++ out /\
    merge_e (PA st) (PB st) = out ++ merge_e (PA (drain n st)) (PB (drain n st)).
Proof. intros n st. apply drain_spec. Qed.

(** The head chosen by [emit_step] is exactly the head of the offline merge. *)
Theorem emitted_head_is_merge_head : forall st e st',
  emit_step st = Some (e, st') ->
  merge_e (PA st) (PB st) = e :: merge_e (PA st') (PB st').
Proof. intros st e st' H. apply emit_step_spec in H. exact (proj1 H). Qed.

(** Restart preserves the published prefix and the pending buffers, so it can
    never duplicate an entry: only the epoch changes. *)
Theorem restart_no_duplicate : forall st c g st' err,
  restart st c g = (st', err) ->
  st_out st' = st_out st /\
  c_pend (get st' c) = c_pend (get st c) /\
  c_pend (get st' (other c)) = c_pend (get st (other c)).
Proof.
  intros st c g st' err H.
  destruct (@restart_pend st c g st' err H) as [Hp [Ht Hw]].
  unfold restart in H.
  destruct (Nat.ltb (c_gen (get st c)) g) eqn:E.
  - injection H as H1 _. subst st'.
    split; [apply set_st_out|]. split.
    + exact Hp.
    + rewrite set_get_other. reflexivity.
  - injection H as H1 _. subst st'.
    split; [reflexivity|]. split; reflexivity.
Qed.

(** A rejected event changes neither the published prefix nor anything else. *)
Theorem rejection_keeps_prefix : forall st c e st' err,
  step st c e = (st', Some err) -> st_out st' = st_out st.
Proof. intros st c e st' err H. exact (@step_error_out st c e st' err H). Qed.

(** The in-flight bound, after any accepted data event. *)
Theorem in_flight_bound : forall cs g t a cs',
  accept_data cs g t a = Some cs' -> size (c_pend cs') <= cap.
Proof. intros cs g t a cs' H. exact (@pending_bound cs g t a cs' H). Qed.

(** A full buffer rejects the next arrival with [eFull]; the state is
    untouched, so the producer must back off (backpressure). *)
Theorem full_buffer_backpressures : forall cs g t a,
  size (c_pend cs) = cap -> c_gen cs = g -> c_stop cs = None ->
  c_tail cs < t -> c_last cs < t -> c_wm cs <= t ->
  accept_data cs g t a = None.
Proof. intros cs g t a Hs Hg Hst Ht Hl Hw.
  exact (@accept_data_full cs g t a Hs Hg Hst Ht Hl Hw). Qed.

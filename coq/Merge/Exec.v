(** * Merge/Exec.v — executable merger and per-channel protocol

    This file is extracted to OCaml; it contains no proofs.  Safety and
    correctness properties are proved in [Merge/Safety.v].

    ## Protocol

    Each channel carries:

      [c_gen]   epoch; a restart bumps it and invalidates older data
      [c_wm]    accepted progress watermark ("no reading below this can arrive")
      [c_tail]  last *emitted* timestamp (0 before the first emission)
      [c_pend]  received-but-unpublished readings, sorted strictly by timestamp
      [c_stop]  final watermark, set by the explicit end marker [Stop]

    Acknowledgements:
      * [Data g t a] is accepted iff [g] is the current epoch, the channel has
        not stopped, [t > c_tail] (strict increase on the channel), [t >= c_wm]
        (does not contradict an accepted progress announcement), the pending
        buffer is below [cap], and [t] is not already pending.
      * [Tick g w] is accepted iff [g] is current, the channel has not stopped,
        and [w >= c_wm] (a regressing announcement is rejected).  An accepted
        tick sets [c_wm := max c_wm w]; the emitted tail is a lower bound, and
        ticks below it are rejected as regressions.
      * [Stop g w] is accepted iff [g] is current, the channel has not stopped,
        and [w >= c_wm].  After it, every further event on the channel is
        rejected with [eStopped].  The final watermark is independent of silence:
        a quiet channel is *not* ended.

    Every rejected event returns the state unchanged.

    ## Emission

    [can_emit c r] says the *future* cannot produce anything that must precede
    entry [(c, r)]:

      * if the other channel stopped, nothing can appear there any more;
      * otherwise its future readings have timestamp [>=] its watermark, and
        the tie rule (A before B) gives
          - A: [ts <= wm] is safe;
          - B: [ts < wm] is safe, and so is [ts <= tail] (A already went past
            [ts], so no A reading at [ts] can follow; a pending A reading at
            [ts] would have [ts] above A's tail and is therefore impossible
            when [ts <= tail]).

    [drain] repeatedly emits the smaller of the two pending heads, if it is
    safe, and stops otherwise.  This is exactly the head of the offline merge
    of the remaining suffixes, which is what makes the published prefix equal
    to the offline merge's prefix. *)

From Coq Require Import List Arith Lia Bool Strings.String.
From Merge Require Import Api Order.
Import ListNotations.

Set Implicit Arguments.

Definition cap : nat := 64.

(** ** Events *)

Inductive Event : Set :=
  | Data : gen -> ts -> amt -> Event
  | Tick : gen -> ts -> Event
  | Stop : gen -> ts -> Event.

Definition event_gen (e : Event) : gen :=
  match e with Data g _ _ => g | Tick g _ => g | Stop g _ => g end.

Definition event_ts (e : Event) : ts :=
  match e with Data _ t _ => t | Tick _ t => t | Stop _ t => t end.

(** ** Errors *)

Inductive Error : Set :=
  | eStaleGen
  | eStopped
  | eOld
  | eBelowWatermark
  | eDuplicate
  | eOutOfOrder
  | eMarkerOld
  | eMarkerStale
  | eFull
  | eInvariant.

Definition err_msg (e : Error) : string :=
  match e with
  | eStaleGen       => "stale generation"
  | eStopped        => "event after stop"
  | eOld            => "reading not above channel tail"
  | eBelowWatermark => "reading below accepted watermark"
  | eDuplicate      => "duplicate timestamp on one channel"
  | eOutOfOrder     => "reading not above the last received timestamp"
  | eMarkerOld      => "marker below accepted watermark"
  | eMarkerStale    => "marker from stale generation"
  | eFull           => "per-channel input bound exceeded"
  | eInvariant      => "internal invariant violated"
  end.

(** ** State *)

Record CState : Set := mkCState {
  c_gen  : gen;
  c_wm   : ts;
  c_tail : ts;
  c_pend : list Reading;
  c_last : ts;
  c_stop : option ts
}.

Definition init_c : CState :=
  {| c_gen := 0; c_wm := 0; c_tail := 0; c_pend := []; c_last := 0;
     c_stop := None |}.

Record MState : Set := mkMState {
  st_A   : CState;
  st_B   : CState;
  st_out : list Entry
}.

Definition init_state : MState :=
  {| st_A := init_c; st_B := init_c; st_out := [] |}.

Definition get (st : MState) (c : Chan) : CState :=
  match c with A => st_A st | B => st_B st end.

Definition set (st : MState) (c : Chan) (cs : CState) : MState :=
  match c with
  | A => {| st_A := cs; st_B := st_B st; st_out := st_out st |}
  | B => {| st_A := st_A st; st_B := cs; st_out := st_out st |}
  end.

Definition other (c : Chan) : Chan := match c with A => B | B => A end.

(** ** Buffer helpers *)

Fixpoint size (l : list Reading) : nat :=
  match l with [] => 0 | _ :: t => S (size t) end.

Fixpoint has_ts (t : ts) (l : list Reading) : bool :=
  match l with
  | [] => false
  | r :: tl => if Nat.eqb (r_ts r) t then true else has_ts t tl
  end.

Lemma size_cons : forall r l, size (r :: l) = S (size l).
Proof. reflexivity. Qed.

(** Insert keeping strict increase; [None] means the timestamp is already
    present on this channel, which violates the input contract. *)
Fixpoint insert (r : Reading) (l : list Reading) : option (list Reading) :=
  match l with
  | [] => Some [r]
  | s :: tl =>
      if Nat.ltb (r_ts r) (r_ts s) then Some (r :: l)
      else if Nat.ltb (r_ts s) (r_ts r) then
        match insert r tl with
        | None => None
        | Some l' => Some (s :: l')
        end
      else None
  end.

(** ** Emission *)

Definition can_emit (st : MState) (c : Chan) (r : Reading) : bool :=
  let d := other c in
  let cd := get st d in
  match c_stop cd with
  | Some _ => true
  | None =>
      match c with
      | A => Nat.leb (r_ts r) (c_wm cd)
      | B => Nat.ltb (r_ts r) (c_wm cd) || Nat.leb (r_ts r) (c_tail cd)
      end
  end.

(** A primitive decision max.  [Nat.max] extracts to a unary recursion and is
    unusable at million-event scale; this extracts to OCaml's native [<=]. *)
Definition max_ts (a b : ts) : ts := if Nat.leb a b then b else a.

Lemma max_ts_eq : forall a b, max_ts a b = Nat.max a b.
Proof. intros a b. unfold max_ts. destruct (Nat.leb a b) eqn:E. apply Nat.leb_le in E. lia. apply Nat.leb_gt in E. lia. Qed.

(** Pop the publishable head of [c]'s buffer, if there is one. *)
Definition pop_emit (st : MState) (c : Chan) : option (Entry * MState) :=
  let cs := get st c in
  match c_pend cs with
  | [] => None
  | r :: tl =>
      if can_emit st c r then
        Some ((c, r), set st c {| c_gen := c_gen cs; c_wm := c_wm cs;
                                 c_tail := max_ts (c_tail cs) (r_ts r);
                                 c_pend := tl; c_last := c_last cs;
                                 c_stop := c_stop cs |})
      else None
  end.

(** One emission step: take the smaller pending head, if safe.  When the
    timestamps are equal the order is A before B, matching [Order.entry_lt]. *)
Definition emit_step (st : MState) : option (Entry * MState) :=
  match c_pend (st_A st), c_pend (st_B st) with
  | [], [] => None
  | rA :: _, [] => pop_emit st A
  | [], rB :: _ => pop_emit st B
  | rA :: _, rB :: _ =>
      if Nat.ltb (r_ts rA) (r_ts rB) then pop_emit st A
      else if Nat.ltb (r_ts rB) (r_ts rA) then pop_emit st B
      else pop_emit st A
  end.

(** Drain with explicit fuel (the sum of the current buffer sizes).  Every
    iteration either emits one reading or stops, so the initial size is a
    sufficient bound. *)
Fixpoint drain (n : nat) (st : MState) : MState :=
  match n with
  | 0 => st
  | S n' =>
      match emit_step st with
      | None => st
      | Some (e, st') =>
          drain n' {| st_A := st_A st'; st_B := st_B st';
                     st_out := st_out st' ++ [e] |}
      end
  end.

(** ** Acceptance *)

(** Marker acceptance: current epoch, not stopped, non-regressing watermark. *)
Definition accept_marker (cs : CState) (g : gen) (w : ts) : option CState :=
  if Bool.eqb (Nat.eqb g (c_gen cs)) true then
    match c_stop cs with
    | Some _ => None
    | None =>
        if Nat.leb (c_wm cs) w
        then Some {| c_gen := c_gen cs; c_wm := w;
                     c_tail := c_tail cs; c_pend := c_pend cs;
                     c_last := c_last cs; c_stop := c_stop cs |}
        else None
    end
  else None.

(** Data acceptance.  Returns the updated channel on success. *)
Definition accept_data (cs : CState) (g : gen) (t : ts) (a : amt)
  : option CState :=
  if Nat.eqb g (c_gen cs) then
    match c_stop cs with
    | Some _ => None
    | None =>
        if Nat.ltb (c_tail cs) t then          (* strictly above emitted tail *)
          if Nat.ltb (c_last cs) t then        (* strictly increasing per channel *)
            if Nat.leb (c_wm cs) t then        (* not below accepted watermark *)
              if Nat.ltb (size (c_pend cs)) cap then
                match insert (mkReading t a) (c_pend cs) with
                | Some l' => Some {| c_gen := c_gen cs; c_wm := c_wm cs;
                                    c_tail := c_tail cs; c_pend := l';
                                    c_last := t; c_stop := c_stop cs |}
                | None => None
                end
              else None
            else None
          else None
        else None
    end
  else None.

(** Classify the reason for a data rejection, for the checker's log. *)
Definition data_error (cs : CState) (g : gen) (t : ts) : Error :=
  if negb (Nat.eqb g (c_gen cs)) then eStaleGen
  else match c_stop cs with
       | Some _ => eStopped
       | None =>
           if Nat.ltb (c_tail cs) t then
             if Nat.ltb (c_last cs) t then
               if Nat.leb (c_wm cs) t then
                 if Nat.ltb (size (c_pend cs)) cap then eDuplicate else eFull
               else eBelowWatermark
             else eOutOfOrder
           else eOld
       end.

(** Classify the reason for a marker rejection. *)
Definition marker_error (cs : CState) (g : gen) : Error :=
  if negb (Nat.eqb g (c_gen cs)) then eMarkerStale
  else match c_stop cs with
       | Some _ => eStopped
       | None => eMarkerOld
       end.

(** ** The step function

    [step_on st c e] handles event [e] on channel [c].  On rejection it
    returns the *unchanged* state together with the reason. *)

Definition step_on (st : MState) (c : Chan) (e : Event)
  : MState * option Error :=
  let cs := get st c in
  match e with
  | Data g t a =>
      match accept_data cs g t a with
      | Some cs' => (drain (size (c_pend cs) + 1) (set st c cs'), None)
      | None => (st, Some (data_error cs g t))
      end
  | Tick g w =>
      match accept_marker cs g w with
      | Some cs' => (set st c cs', None)  (* only the watermark moves *)
      | None => (st, Some (marker_error cs g))
      end
  | Stop g w =>
      match accept_marker cs g w with
      | Some cs' => (set st c {| c_gen := c_gen cs'; c_wm := c_wm cs';
                              c_tail := c_tail cs'; c_pend := c_pend cs';
                              c_last := c_last cs'; c_stop := Some w |}, None)
      | None => (st, Some (marker_error cs g))
      end
  end.

Record Outcome : Set := mkOutcome {
  o_state : MState;
  o_error : option Error
}.

Definition run (st : MState) (c : Chan) (e : Event) : Outcome :=
  let (st', err) := step_on st c e in
  {| o_state := st'; o_error := err |}.

(** A restart bumps the epoch of channel [c] to [g].  It must strictly
    increase; otherwise it is rejected.  The pending readings and the emitted
    tail are kept: the clock does not reset, so the published prefix stays
    monotone. *)
Definition restart (st : MState) (c : Chan) (g : gen)
  : MState * option Error :=
  let cs := get st c in
  if Nat.ltb (c_gen cs) g
  then (set st c {| c_gen := g; c_wm := c_wm cs; c_tail := c_tail cs;
                    c_pend := c_pend cs; c_last := c_last cs;
                    c_stop := c_stop cs |}, None)
  else (st, Some eStaleGen).

(** Drain after ticks and stops too, so that a progress announcement can
    release readings that were previously blocked. *)
Definition step (st : MState) (c : Chan) (e : Event)
  : MState * option Error :=
  match e with
  | Tick _ _ | Stop _ _ =>
      let (st', err) := step_on st c e in
      match err with
      | None => (drain (size (c_pend (get st' A)) + size (c_pend (get st' B)))
                     st', None)
      | Some _ => (st', err)
      end
  | Data _ _ _ => step_on st c e
  end.

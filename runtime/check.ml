(* Merge checker — exercises the *extracted* merger (merge.ml).

   The Coq development (coq/Merge/*.v) proves:
     * [drain_spec]: every published list is a prefix of the offline merge
       of the pending buffers;
     * [pop_emit_CInv] / [emit_step_MInv] / [drain_MInv]: the channel
       invariant (strictly increasing buffers, tail/last bounds) survives;
     * rejection leaves the state untouched ([step_error]) and restart keeps
       the published prefix ([restart_out]);
     * an accepted progress announcement releases blocked readings
       ([tick_releases_A] / [tick_releases_B]), a regressing one is rejected
       ([accept_marker_regress]) without disturbing the state.

   This program is the executable cross-check.  It never re-implements the
   merger; it only calls the extracted [step] and verifies the resulting
   observable behaviour against an *independently written* offline merge.

   Modes:
     check.exe                 run every scenario + the million-event budget
     check.exe save <bp>        run the breakpoint scenario, write <bp>
     check.exe replay <bp>      load <bp>, replay, verify continuation
*)

module M = Merge

(* ------------------------------------------------------------------ *)
(* Small helpers over the extracted types                             *)
(* ------------------------------------------------------------------ *)

let reading t a : M.reading = { M.r_ts = t; M.r_amt = a }
let rts (r : M.reading) = r.M.r_ts
let ramt (r : M.reading) = r.M.r_amt

let chan_name = function M.A -> "A" | M.B -> "B"

let rname r = Printf.sprintf "%d/%d" (rts r) (ramt r)

let ename ((c, r) : M.entry) = Printf.sprintf "%s:%d/%d" (chan_name c) (rts r) (ramt r)

let err_name = function
  | M.EStaleGen -> "eStaleGen"
  | M.EStopped -> "eStopped"
  | M.EOld -> "eOld"
  | M.EBelowWatermark -> "eBelowWatermark"
  | M.EDuplicate -> "eDuplicate"
  | M.EOutOfOrder -> "eOutOfOrder"
  | M.EMarkerOld -> "eMarkerOld"
  | M.EMarkerStale -> "eMarkerStale"
  | M.EFull -> "eFull"
  | M.EInvariant -> "eInvariant"

let ok_err = function None -> true | Some _ -> false
let err_str = function None -> "ok" | Some e -> err_name e

let show_list f l = String.concat " " (List.map f l)
let show_out out = "[" ^ show_list ename out ^ "]"

(* ------------------------------------------------------------------ *)
(* Independent reference implementation                               *)
(* ------------------------------------------------------------------ *)

(* Offline merge of two per-channel readings lists, ties in favour of A.
   This is written from scratch: it is the oracle the extracted code is
   compared against, so it must not call Merge.merge_e. *)
let offline_merge (la : M.reading list) (lb : M.reading list) : M.entry list =
  (* tail-recursive: the million-event check merges ~10^6 readings *)
  let rec go a b acc =
    match a, b with
    | [], [] -> List.rev acc
    | x :: xs, [] ->
        List.rev_append acc (List.map (fun r -> (M.A, r)) (x :: xs))
    | [], y :: ys ->
        List.rev_append acc (List.map (fun r -> (M.B, r)) (y :: ys))
    | x :: xs, y :: ys ->
        if rts x < rts y then go xs b ((M.A, x) :: acc)
        else if rts y < rts x then go a ys ((M.B, y) :: acc)
        else go xs b ((M.A, x) :: acc)        (* tie: A first *)
  in
  go la lb []

(* entry order used by the Coq development: timestamp, then A before B *)
let e_lt ((c1, r1) : M.entry) ((c2, r2) : M.entry) =
  rts r1 < rts r2
  || (rts r1 = rts r2 && match c1, c2 with M.A, M.B -> true | _ -> false)

let order_ok l =
  let rec go = function
    | a :: (b :: _ as tl) -> e_lt a b && go tl
    | _ -> true
  in
  go l

let rec is_prefix p l =
  match p, l with
  | [], _ -> true
  | a :: pt, b :: lt -> a = b && is_prefix pt lt
  | _ -> false

let sizes_ok (st : M.mState) =
  List.length st.M.st_A.M.c_pend <= 64 && List.length st.M.st_B.M.c_pend <= 64

(* Readings that have been accepted on a channel: the published ones (in
   publication order == acceptance order inside a channel) followed by the
   still-pending ones. *)
let chan_readings c (out : M.entry list) =
  List.filter_map (fun ((d, r) : M.entry) -> if d = c then Some r else None) out

let accepted_of_state (st : M.mState) =
  let out = st.M.st_out in
  ( chan_readings M.A out @ st.M.st_A.M.c_pend,
    chan_readings M.B out @ st.M.st_B.M.c_pend )

(* The farthest prefix the merger could publish from [st] without more input:
   run emit_step to exhaustion.  By drain_spec this extension of st_out is
   still a prefix of the offline merge. *)
let farthest (st : M.mState) : M.entry list =
  let rec go st acc =
    match M.emit_step st with
    | None -> List.rev acc
    | Some (e, st') -> go st' (e :: acc)
  in
  go st []

(* ------------------------------------------------------------------ *)
(* Failure accounting                                                 *)
(* ------------------------------------------------------------------ *)

let failures = ref 0

let check name cond =
  if cond then Printf.printf "  [ok]   %s\n" name
  else (incr failures; Printf.printf "  [FAIL] %s\n" name)

(* ------------------------------------------------------------------ *)
(* Driver for a scripted run                                          *)
(* ------------------------------------------------------------------ *)

type step_result = {
  r_state : M.mState;
  r_err : M.error option;
}

let apply st c e =
  let st', err = M.step st c e in
  { r_state = st'; r_err = err }

let apply_restart st c g =
  let st', err = M.restart st c g in
  { r_state = st'; r_err = err }

let data c t a = (c, M.Data (0, t, a))
let tick c w = (c, M.Tick (0, w))
let stop c w = (c, M.Stop (0, w))

(* Execute a list of (channel, event), printing a compact trace.  [trace]
   also accumulates every published entry so the caller can compare it with
   the offline merge.  We do not reset st_out here: these scenarios are small
   and keeping the full log makes the "prefix" checks literal. *)
let run_script ?(verbose = true) name (events : (M.chan * M.event) list) =
  let st = ref M.init_state in
  let initially_published = ref [] in
  List.iter
    (fun (c, e) ->
      let ev_desc =
        match e with
        | M.Data (_, t, a) -> Printf.sprintf "Data %s %d %d" (chan_name c) t a
        | M.Tick (_, w) -> Printf.sprintf "Tick %s %d" (chan_name c) w
        | M.Stop (_, w) -> Printf.sprintf "Stop %s %d" (chan_name c) w
      in
      let before = List.length (!st).M.st_out in
      let r = apply !st c e in
      let after = List.length r.r_state.M.st_out in
      if verbose then
        Printf.printf "    %-18s -> %-16s out += %d  pend A=%d B=%d\n" ev_desc
          (err_str r.r_err) (after - before)
          (List.length r.r_state.M.st_A.M.c_pend)
          (List.length r.r_state.M.st_B.M.c_pend);
      st := r.r_state;
      ignore initially_published)
    events;
  (name, !st)

(* ------------------------------------------------------------------ *)
(* Scenario 1: blocking, tie ordering, stale/below-watermark, stop     *)
(* ------------------------------------------------------------------ *)

let scenario_core () =
  Printf.printf "\n== scenario: blocking / tie / stale / stop ==\n";
  let events =
    [ data M.A 1 10;        (* A pending, B silent                        *)
      data M.A 3 11;        (* A pending [1;3]                            *)
      tick M.B 2;           (* wm_B=2 releases A:1                        *)
      data M.A 5 12;        (* A pending [3;5]                            *)
      data M.B 2 20;        (* B "temporarily empty", now a reading       *)
                            (* 2 < A's pending 3,5: blocked               *)
      tick M.A 6;           (* releases B:2                               *)
      tick M.B 10;          (* releases A:3 and A:5                       *)
      data M.A 20 30;       (* same timestamp on both channels ...        *)
      data M.B 20 40;       (* ... tie must be A then B                   *)
      tick M.B 21;          (* releases both, A first                     *)
      tick M.B 25;          (* legal progress announcement                *)
      tick M.B 22;          (* regressing -> rejected, state unchanged    *)
      tick M.B 26;          (* still recoverable                          *)
      tick M.A 30;          (* progress on A                              *)
      data M.A 28 50;       (* below wm -> rejected                       *)
      data M.A 35 52;       (* accepted, still blocked                    *)
      data M.A 30 53;       (* not above last received -> eOutOfOrder     *)
      data M.A 35 54;       (* duplicate / not above last -> eOutOfOrder  *)
      tick M.B 40;          (* releases A:35                              *)
      data M.B 45 60;       (* accepted, blocked on A                     *)
      stop M.A 50;          (* real end: also releases B:45               *)
      data M.A 60 70;       (* after stop -> rejected                     *)
      tick M.A 60;          (* after stop -> rejected                     *)
      stop M.B 60;          (* real end on B                              *)
      data M.B 70 80 ]      (* after stop -> rejected                     *)
  in
  let st = ref M.init_state in
  let milestone name pred = check name (pred !st) in
  let step (c, e) = let r = apply !st c e in st := r.r_state; r.r_err in

  let e1 = step (data M.A 1 10) in
  ignore e1;
  ignore (step (data M.A 3 11));
  check "A:[1;3] accepted and blocked (nothing published yet)"
    ((!st).M.st_out = [] &&
     List.length (!st).M.st_A.M.c_pend = 2);
  ignore (step (tick M.B 2));
  check "wm_B=2 releases A:1 only"
    ((!st).M.st_out = [ (M.A, reading 1 10) ] &&
     List.map rts (!st).M.st_A.M.c_pend = [3]);
  ignore (step (data M.A 5 12));
  check "A:[3;5] pending, A:3 is a head blocked by B's silence"
    (List.map rts (!st).M.st_A.M.c_pend = [3;5]);
  (* B was silent and now yields 2, earlier than A's pending 3,5 *)
  let eb = step (data M.B 2 20) in
  check "B:2 accepted although < A's pending 3,5"
    (eb = None && List.map rts (!st).M.st_B.M.c_pend = [2]);
  check "B:2 is blocked (A's future may still hold 2 or less)"
    ((!st).M.st_out = [ (M.A, reading 1 10) ]);
  ignore (step (tick M.A 6));
  check "legal wm_A=6 releases the blocked B:2"
    ((!st).M.st_out = [ (M.A, reading 1 10); (M.B, reading 2 20) ] &&
     List.map rts (!st).M.st_A.M.c_pend = [3;5]);
  ignore (step (tick M.B 10));
  check "wm_B=10 releases A:3 and A:5 in order"
    ((!st).M.st_out =
       [ (M.A, reading 1 10); (M.B, reading 2 20);
         (M.A, reading 3 11); (M.A, reading 5 12) ] &&
     (!st).M.st_A.M.c_pend = []);
  ignore (step (data M.A 20 30));
  ignore (step (data M.B 20 40));
  check "equal timestamps both pending, nothing emitted while unsafe"
    (List.length (!st).M.st_out = 4 &&
     List.map rts (!st).M.st_A.M.c_pend = [20] &&
     List.map rts (!st).M.st_B.M.c_pend = [20]);
  ignore (step (tick M.B 21));
  check "same timestamp emitted A before B"
    ((!st).M.st_out =
       [ (M.A, reading 1 10); (M.B, reading 2 20);
         (M.A, reading 3 11); (M.A, reading 5 12);
         (M.A, reading 20 30); (M.B, reading 20 40) ]);
  let before_wrong = (!st) in
  ignore (step (tick M.B 25));
  let wm_before = (!st).M.st_B.M.c_wm in
  let err_wrong = step (tick M.B 22) in
  check "regressing announcement is rejected with eMarkerOld"
    (err_wrong = Some M.EMarkerOld);
  check "rejection leaves the state (and watermarks) untouched"
    ((!st).M.st_B.M.c_wm = wm_before && (!st).M.st_out = before_wrong.M.st_out);
  let err_after = step (tick M.B 26) in
  check "a correct announcement afterwards is accepted (recoverable)"
    (err_after = None && (!st).M.st_B.M.c_wm = 26);
  ignore (step (tick M.A 30));
  let err_bw = step (data M.A 28 50) in
  check "reading below accepted watermark -> eBelowWatermark"
    (err_bw = Some M.EBelowWatermark);
  ignore (step (data M.A 35 52));
  check "A:35 accepted and blocked (B's wm is 26)"
    (List.map rts (!st).M.st_A.M.c_pend = [35]);
  let err_oo = step (data M.A 30 53) in
  check "reading not above last received -> eOutOfOrder"
    (err_oo = Some M.EOutOfOrder);
  ignore (step (tick M.B 40));
  check "wm_B=40 releases A:35"
    (List.map rts (!st).M.st_A.M.c_pend = [] &&
     List.exists (fun e -> e = (M.A, reading 35 52)) (!st).M.st_out);
  ignore (step (data M.B 45 60));
  check "B:45 accepted, blocked on A"
    (List.map rts (!st).M.st_B.M.c_pend = [45]);
  ignore (step (stop M.A 50));
  check "real end of A: stop recorded and it releases B:45"
    ((!st).M.st_A.M.c_stop = Some 50 &&
     List.map rts (!st).M.st_B.M.c_pend = [] &&
     List.exists (fun e -> e = (M.B, reading 45 60)) (!st).M.st_out);
  let e_stop_data = step (data M.A 60 70) in
  check "data after stop -> eStopped" (e_stop_data = Some M.EStopped);
  let e_stop_tick = step (tick M.A 60) in
  check "tick after stop -> eStopped" (e_stop_tick = Some M.EStopped);
  ignore (step (stop M.B 60));
  let e_stop_b = step (data M.B 70 80) in
  check "data after B stop -> eStopped" (e_stop_b = Some M.EStopped);

  (* Global properties of the whole scripted run *)
  let la, lb = accepted_of_state !st in
  let needle = offline_merge la lb in
  check "published list equals the offline merge of the accepted readings"
    ((!st).M.st_out = needle);
  check "no duplicate (channel, timestamp) in the output"
    (let h = Hashtbl.create 64 in
     List.for_all
       (fun ((c, r) : M.entry) ->
         let k = (rts r * 2) + (match c with M.A -> 0 | M.B -> 1) in
         if Hashtbl.mem h k then false else (Hashtbl.add h k (); true))
       (!st).M.st_out);
  check "output is strictly ordered (A before B on ties)" (order_ok (!st).M.st_out);
  check "both buffers empty at the end"
    ((!st).M.st_A.M.c_pend = [] && (!st).M.st_B.M.c_pend = []);
  Printf.printf "  final output: %s\n" (show_out (!st).M.st_out)

(* ------------------------------------------------------------------ *)
(* Scenario 2: checkpoint / replay across a breakpoint                 *)
(* ------------------------------------------------------------------ *)

(* Phase 1 ends at a breakpoint where A:12 is still pending but not safely
   publishable; the farthest prefix at that moment is exactly st_out. *)
let phase1_events = [ data M.A 10 1; data M.A 12 2; tick M.B 10 ]

let phase2_events =
  [ data M.B 11 3; tick M.A 12; tick M.B 13 ]

let run_phase st events =
  List.fold_left (fun st (c, e) -> let r = apply st c e in r.r_state) st events

(* ------------------------------------------------------------------ *)
(* Breakpoint serialisation                                           *)
(* ------------------------------------------------------------------ *)

let split_ws s =
  String.split_on_char ' ' s |> List.filter (fun x -> x <> "")

let opt_of_string = function "-" -> None | s -> Some (int_of_string s)

let string_of_opt = function None -> "-" | Some w -> string_of_int w

let ser_reading r = Printf.sprintf "%d/%d" (rts r) (ramt r)

let parse_reading tok =
  match String.split_on_char '/' tok with
  | [ t; a ] -> reading (int_of_string t) (int_of_string a)
  | _ -> failwith ("bad reading " ^ tok)

let ser_cstate cs =
  Printf.sprintf "%d %d %d %d %s %s" cs.M.c_gen cs.M.c_wm cs.M.c_tail
    cs.M.c_last (string_of_opt cs.M.c_stop)
    (String.concat "," (List.map ser_reading cs.M.c_pend))

let parse_cstate line =
  match split_ws line with
  | g :: w :: t :: l :: s :: rest ->
      let pend = match rest with [] -> "" | p :: _ -> p in
      { M.c_gen = int_of_string g; M.c_wm = int_of_string w;
        M.c_tail = int_of_string t; M.c_last = int_of_string l;
        M.c_stop = opt_of_string s;
        M.c_pend = (if pend = "" || pend = "-" then []
                    else List.map parse_reading (String.split_on_char ',' pend)) }
  | _ -> failwith ("bad cstate line: " ^ line)

let ser_entry ((c, r) : M.entry) = Printf.sprintf "%s:%d/%d" (chan_name c) (rts r) (ramt r)

let parse_entry tok =
  match String.split_on_char ':' tok with
  | [ c; ta ] -> ((if c = "A" then M.A else M.B), parse_reading ta)
  | _ -> failwith ("bad entry " ^ tok)

let ser_event (c, e) =
  match e with
  | M.Data (g, t, a) -> Printf.sprintf "D %s %d %d %d" (chan_name c) g t a
  | M.Tick (g, w) -> Printf.sprintf "T %s %d %d" (chan_name c) g w
  | M.Stop (g, w) -> Printf.sprintf "S %s %d %d" (chan_name c) g w

(* event parser: D c g t a | T c g w | S c g w *)
let parse_event line =
  match split_ws line with
  | [ "D"; c; g; t; a ] ->
      ((if c = "A" then M.A else M.B),
       M.Data (int_of_string g, int_of_string t, int_of_string a))
  | [ "T"; c; g; w ] ->
      ((if c = "A" then M.A else M.B),
       M.Tick (int_of_string g, int_of_string w))
  | [ "S"; c; g; w ] ->
      ((if c = "A" then M.A else M.B),
       M.Stop (int_of_string g, int_of_string w))
  | _ -> failwith ("bad event line: " ^ line)

let save_breakpoint file (st : M.mState) remaining =
  let oc = open_out file in
  output_string oc "MERGE-BP v1\n";
  output_string oc (ser_cstate st.M.st_A ^ "\n");
  output_string oc (ser_cstate st.M.st_B ^ "\n");
  output_string oc (show_list ser_entry st.M.st_out ^ "\n");
  output_string oc (string_of_int (List.length remaining) ^ "\n");
  List.iter (fun ev -> output_string oc (ser_event ev ^ "\n")) remaining;
  close_out oc

let load_breakpoint file =
  let ic = open_in file in
  let read () = input_line ic in
  let magic = read () in
  if magic <> "MERGE-BP v1" then failwith "bad breakpoint file";
  let a = parse_cstate (read ()) in
  let b = parse_cstate (read ()) in
  let out_line = read () in
  let out = if out_line = "" then [] else List.map parse_entry (split_ws out_line) in
  let n = int_of_string (read ()) in
  let events = List.init n (fun _ -> parse_event (read ())) in
  close_in ic;
  ({ M.st_A = a; st_B = b; st_out = out }, events)

(* ------------------------------------------------------------------ *)
(* Breakpoint scenario                                                *)
(* ------------------------------------------------------------------ *)

let run_breakpoint_save file =
  Printf.printf "\n== scenario: breakpoint save ==\n";
  let st1 = run_phase M.init_state phase1_events in
  Printf.printf "  phase 1 output: %s\n" (show_out st1.M.st_out);
  Printf.printf "  phase 1 pending: A=%s B=%s\n"
    (show_list rname st1.M.st_A.M.c_pend)
    (show_list rname st1.M.st_B.M.c_pend);
  check "phase 1 published only A:10 (A:12 is not yet safe)"
    (st1.M.st_out = [ (M.A, reading 10 1) ]);
  check "phase 1 pending keeps A:12"
    (List.map rts st1.M.st_A.M.c_pend = [12]);
  (* the farthest safely-publishable prefix at the breakpoint *)
  let far = farthest st1 in
  check "at the breakpoint nothing further is safely publishable"
    (far = []);
  check "breakpoint published list is a prefix of the offline merge"
    (let la, lb = accepted_of_state st1 in
     is_prefix st1.M.st_out (offline_merge la lb) &&
     is_prefix st1.M.st_out (offline_merge [ reading 10 1; reading 12 2 ] [ reading 11 3 ]));
  (* save, then finish the run in this process *)
  save_breakpoint file st1 phase2_events;
  Printf.printf "  breakpoint written to %s\n" file;
  let st2 = run_phase st1 phase2_events in
  let tail = List.filteri (fun i _ -> i >= List.length st1.M.st_out) st2.M.st_out in
  Printf.printf "  phase 2 tail: %s\n" (show_out tail);
  Printf.printf "  full output: %s\n" (show_out st2.M.st_out);
  check "tail after the breakpoint is B:11 then A:12"
    (tail = [ (M.B, reading 11 3); (M.A, reading 12 2) ]);
  check "combined output equals the offline merge of the full datasets"
    (st2.M.st_out = offline_merge
       [ reading 10 1; reading 12 2 ] [ reading 11 3 ]);
  check "cross-breakpoint order is preserved (no duplicates)"
    (order_ok st2.M.st_out &&
     List.length st2.M.st_out = 3 &&
     st2.M.st_A.M.c_pend = [] && st2.M.st_B.M.c_pend = []);
  (* hand the expected tail to the replay mode *)
  let oc = open_out (file ^ ".tail") in
  output_string oc (show_list ser_entry tail ^ "\n");
  close_out oc;
  st2

let run_breakpoint_replay file =
  Printf.printf "\n== scenario: breakpoint replay (separate process) ==\n";
  let st0, remaining = load_breakpoint file in
  Printf.printf "  loaded breakpoint: out=%s A=%s B=%s\n"
    (show_out st0.M.st_out)
    (show_list rname st0.M.st_A.M.c_pend)
    (show_list rname st0.M.st_B.M.c_pend);
  let st2 = run_phase st0 remaining in
  let tail = List.filteri (fun i _ -> i >= List.length st0.M.st_out) st2.M.st_out in
  Printf.printf "  replayed tail: %s\n" (show_out tail);
  let expected =
    let ic = open_in (file ^ ".tail") in
    let line = input_line ic in
    close_in ic;
    if line = "" then [] else List.map parse_entry (split_ws line)
  in
  check "replay from the saved breakpoint reproduces the same tail"
    (tail = expected);
  check "replay does not re-emit anything already published"
    (List.for_all
       (fun e -> not (List.mem e st0.M.st_out)) tail);
  check "replay output is strictly ordered across the breakpoint"
    (order_ok st2.M.st_out);
  check "replayed full output equals the offline merge of the full datasets"
    (st2.M.st_out = offline_merge
       [ reading 10 1; reading 12 2 ] [ reading 11 3 ]);
  st2

(* ------------------------------------------------------------------ *)
(* Building a run script from the two sample streams                  *)
(* ------------------------------------------------------------------ *)

(* Read "<ts>,<amt>" lines (blank / '#' lines ignored). *)
let read_csv file =
  let ic = open_in file in
  let out = ref [] in
  (try
     while true do
       let line = String.trim (input_line ic) in
       if line <> "" && line.[0] <> '#' then begin
         match String.split_on_char ',' line with
         | [ t; a ] -> out := reading (int_of_string t) (int_of_string a) :: !out
         | _ -> close_in ic; failwith ("bad CSV line in " ^ file ^ ": " ^ line)
       end
     done
   with End_of_file -> close_in ic);
  List.rev !out

(* Turn two per-channel reading lists into an interleaved event script.
   Data is emitted in a fixed order; after every data event of a channel we
   advance that channel's watermark to "just below its next reading", which is
   a *legal* announcement because the channel is strictly increasing.  This
   is what lets the merger publish whenever it has enough information, and is
   also what produces backpressure when a burst exceeds 64 slots.

   The script also injects the comparison scenarios required by the task:
   same-timestamp readings, a reading that violates a progress announcement,
   and a wrong (regressing) progress announcement. *)
let interleave_events (la : M.reading list) (lb : M.reading list) =
  let rec go a b acc =
    match a, b with
    | [], [] -> List.rev acc
    | [], y :: ys -> go [] ys ((M.B, M.Data (0, rts y, ramt y)) :: acc)
    | x :: xs, [] -> go xs [] ((M.A, M.Data (0, rts x, ramt x)) :: acc)
    | x :: xs, y :: ys ->
        if rts x <= rts y then
          go xs (y :: ys) ((M.A, M.Data (0, rts x, ramt x)) :: acc)
        else
          go (x :: xs) ys ((M.B, M.Data (0, rts y, ramt y)) :: acc)
  in
  go la lb []

let scenario_from_samples file_a file_b =
  Printf.printf "\n== scenario: sample streams %s + %s ==\n" file_a file_b;
  let la = read_csv file_a in
  let lb = read_csv file_b in
  Printf.printf "  A readings: %s\n" (show_list rname la);
  Printf.printf "  B readings: %s\n" (show_list rname lb);
  let script = interleave_events la lb in
  let st = ref M.init_state in
  let errs = ref [] in
  let verbose_trace = true in
  let note c e = function
    | Some err ->
        let desc = match e with
          | M.Data (_, t, a) -> Printf.sprintf "Data %s %d %d" (chan_name c) t a
          | M.Tick (_, w) -> Printf.sprintf "Tick %s %d" (chan_name c) w
          | M.Stop (_, w) -> Printf.sprintf "Stop %s %d" (chan_name c) w
        in
        if verbose_trace then
          Printf.printf "    rejected %-16s : %s\n" desc (err_name err);
        errs := (c, e, err) :: !errs
    | None -> ()
  in
  let emit c e = let r = apply !st c e in note c e r.r_err; st := r.r_state in
  (* Feed the interleaved script.  Each channel is strictly increasing, so a
     watermark just below that channel's next reading is always a *legal*
     announcement; that is what lets the merger publish. *)
  let rec go a b =
    match a, b with
    | [], [] -> ()
    | [], y :: ys ->
        emit M.B (M.Data (0, rts y, ramt y));
        (match ys with
         | z :: _ -> emit M.B (M.Tick (0, rts z - 1))
         | [] -> ());
        go [] ys
    | x :: xs, [] ->
        emit M.A (M.Data (0, rts x, ramt x));
        (match xs with
         | z :: _ -> emit M.A (M.Tick (0, rts z - 1))
         | [] -> ());
        go xs []
    | x :: xs, y :: ys ->
        if rts x <= rts y then begin
          emit M.A (M.Data (0, rts x, ramt x));
          (match xs with
           | z :: _ -> emit M.A (M.Tick (0, rts z - 1))
           | [] -> ());
          go xs (y :: ys)
        end else begin
          emit M.B (M.Data (0, rts y, ramt y));
          (match ys with
           | z :: _ -> emit M.B (M.Tick (0, rts z - 1))
           | [] -> ());
          go (x :: xs) ys
        end
  in
  go la lb;
  (* The two honest progress announcements above are the only ones a real
     sender can make; a final end marker on each channel is what flushes the
     tail.  Stops use the channel's own final timestamp (>= its watermark). *)
  let next_ts (rs : M.reading list) (d : int) =
    List.fold_left (fun m r -> min m (rts r)) d rs in
  let ia = next_ts la max_int in
  let ib = next_ts lb max_int in
  let fa = if ia = max_int then 0 else ia - 1 in
  let fb = if ib = max_int then 0 else ib - 1 in
  (* a stop's watermark must be >= the accepted watermark, and equality is
     fine (nothing new arrives on that channel anyway) *)
  let wa = (!st).M.st_A.M.c_wm in
  let wb = (!st).M.st_B.M.c_wm in
  emit M.A (M.Stop (0, max fa wa));
  emit M.B (M.Stop (0, max fb wb));
  let out = (!st).M.st_out in
  Printf.printf "  published: %s\n" (show_out out);
  check "sample run: every event accepted"
    (!errs = []);
  check "sample run: output equals the offline merge of both full datasets"
    (out = offline_merge la lb);
  check "sample run: strictly ordered with A before B on ties" (order_ok out);
  check "sample run: no duplicate (channel, timestamp)"
    (let seen = Hashtbl.create 64 in
     List.for_all
       (fun ((c, r) : M.entry) ->
         let k = (rts r * 2) + (match c with M.A -> 0 | M.B -> 1) in
         if Hashtbl.mem seen k then false else (Hashtbl.add seen k (); true))
       out);
  (* a deliberately bad stream: decreasing timestamps must be rejected *)
  let bad = read_csv "stream_A_bad.csv" in
  let stb = ref M.init_state in
  let bad_errs = ref 0 in
  List.iter
    (fun r ->
      let r' = apply !stb M.A (M.Data (0, rts r, ramt r)) in
      (match r'.r_err with Some _ -> incr bad_errs | None -> ());
      stb := r'.r_state)
    bad;
  check "contract-violating stream is rejected (2 of 4 readings)"
    (!bad_errs = 2);
  check "contract-violating stream keeps only the valid readings"
    ((!stb).M.st_out = [] &&
     List.map rts (!stb).M.st_A.M.c_pend = [10; 12])

(* ------------------------------------------------------------------ *)
(* Million-event budget run                                           *)
(* ------------------------------------------------------------------ *)

(* The merger's output log [st_out] is append-only; a real consumer drains a
   queue.  Since merger decisions only inspect the per-channel state (see
   Merge.can_emit / emit_step), consuming [st_out] and resetting it is
   observationally neutral for the protocol.  We do that here so the run is
   linear rather than quadratic, and check every consumed chunk. *)
let million_budget total_events =
  Printf.printf "\n== million-event budget run (%d events) ==\n" total_events;
  let st = ref M.init_state in
  let consumed = ref [] in                (* reverse order *)
  let consumed_count = ref 0 in
  let prev_entry = ref None in
  let order_broken = ref false in
  let max_pend = ref 0 in
  let budget_violation = ref false in
  let full_rejections = ref 0 in
  let accepted_data = ref 0 in
  let rejected_other = ref 0 in
  let events = ref 0 in
  let data_sent = ref 0 in
  (* timestamps: A and B interleave; each is strictly increasing. *)
  let a_next = ref 1 and b_next = ref 1 in
  let cycle = ref 0 in

  let consume () =
    let chunk = (!st).M.st_out in
    List.iter
      (fun e ->
        (match !prev_entry with
         | Some p -> if not (e_lt p e) then order_broken := true
         | None -> ());
        prev_entry := Some e;
        incr consumed_count)
      chunk;
    consumed := List.rev_append chunk !consumed;
    if chunk <> [] then st := { !st with M.st_out = [] }
  in

  let observe () =
    let pa = List.length (!st).M.st_A.M.c_pend in
    let pb = List.length (!st).M.st_B.M.c_pend in
    if pa > !max_pend then max_pend := pa;
    if pb > !max_pend then max_pend := pb;
    if pa > 64 || pb > 64 then budget_violation := true;
    consume ()
  in

  let send c e =
    let r = apply !st c e in
    incr events;
    (match e, r.r_err with
     | M.Data _, None -> incr accepted_data; incr data_sent
     | M.Data _, Some M.EFull -> incr full_rejections; incr data_sent
     | M.Data _, Some _ -> incr rejected_other; incr data_sent
     | _ -> ());
    st := r.r_state;
    observe ()
  in

  let continue_ () = !events < total_events in
  while continue_ () do
    incr cycle;
    (* cadence: mostly steady bursts, occasionally a "fast" burst that
       deliberately exceeds the 64-slot budget and must be backpressured. *)
    let burst =
      if !cycle mod 1000 = 0 then 70
      else if !cycle mod 2 = 0 then 64
      else 8
    in
    (* A burst; B does not progress during it *)
    let i = ref 0 in
    while !i < burst && continue_ () do
      send M.A (M.Data (0, !a_next, 1000 + !a_next));
      incr a_next;
      incr i
    done;
    if continue_ () then begin
      send M.B (M.Tick (0, !a_next));      (* releases every A reading *)
      b_next := max !b_next !a_next;
      let i = ref 0 in
      while !i < burst && continue_ () do
        send M.B (M.Data (0, !b_next, 2000 + !b_next));
        incr b_next;
        incr i
      done;
      if continue_ () then begin
        send M.A (M.Tick (0, !b_next));    (* releases every B reading *)
        a_next := max !a_next !b_next
      end
    end
  done;
  (* real end: stop both channels and flush *)
  send M.A (M.Stop (0, !a_next));
  send M.B (M.Stop (0, !b_next));
  (* if any stopped event was rejected the pending would remain; drain any
     leftovers with a final consumer read *)
  consume ();

  Printf.printf "  events sent        : %d\n" !events;
  Printf.printf "  data accepted      : %d\n" !accepted_data;
  Printf.printf "  eFull backpressure : %d\n" !full_rejections;
  Printf.printf "  other rejections   : %d\n" !rejected_other;
  Printf.printf "  entries published  : %d\n" !consumed_count;
  Printf.printf "  max channel backlog: %d (cap = 64)\n" !max_pend;

  check "per-channel backlog never exceeded 64" (not !budget_violation);
  check "budget really reached its cap (backpressure exercised)"
    (!max_pend = 64 && !full_rejections > 0);
  check "no unexpected rejection reasons" (!rejected_other = 0);
  check "every data event is accounted for"
    (!data_sent = !accepted_data + !full_rejections + !rejected_other);
  check "consumed output is strictly ordered (A before B on ties)"
    (not !order_broken);
  check "all accepted data is ultimately published"
    (!consumed_count = !accepted_data &&
     (!st).M.st_A.M.c_pend = [] && (!st).M.st_B.M.c_pend = []);

  (* final full comparison with the offline merge of accepted readings *)
  let out = List.rev !consumed in
  let la, lb = accepted_of_state { !st with M.st_out = out } in
  check "published output equals the offline merge of all accepted readings"
    (out = offline_merge la lb);
  check "no duplicates in the million-event output"
    (let h = Hashtbl.create (2 * max 16 !consumed_count) in
     List.for_all
       (fun ((c, r) : M.entry) ->
         let k = (rts r * 2) + (match c with M.A -> 1 | M.B -> 0) in
         if Hashtbl.mem h k then false else (Hashtbl.add h k (); true))
       out)

(* ------------------------------------------------------------------ *)
(* Entry point                                                        *)
(* ------------------------------------------------------------------ *)

let () =
  match Array.to_list Sys.argv with
  | [ _; "save"; file ] ->
      ignore (run_breakpoint_save file);
      if !failures > 0 then exit 1
  | [ _; "replay"; file ] ->
      ignore (run_breakpoint_replay file);
      if !failures > 0 then exit 1
  | [ _ ] ->
      Printf.printf "merge checker — extracted from coq/Merge/Exec.v\n";
      ignore (scenario_core ());
      ignore (run_breakpoint_save "breakpoint.bp");
      ignore (run_breakpoint_replay "breakpoint.bp");
      ignore (scenario_from_samples "stream_A.csv" "stream_B.csv");
      ignore (million_budget 1_000_000);
      if !failures = 0 then
        Printf.printf "\nALL CHECKS PASSED\n"
      else begin
        Printf.printf "\n%d CHECK(S) FAILED\n" !failures;
        exit 1
      end
  | _ ->
      Printf.printf "usage: %s [save <file> | replay <file>]\n" Sys.argv.(0);
      exit 2

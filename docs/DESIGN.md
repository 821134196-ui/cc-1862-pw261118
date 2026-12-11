# Proof structure and design notes

## Layers

```
Api.v      Chan, chan_lt (A<B), Reading, gen, Watermark
Order.v    Entry = Chan * Reading; entry_lt; SortedE; merge_fuel/merge_e
Exec.v     Event, CState, MState, accept_*, can_emit, pop_emit, emit_step,
           drain, step_on, step, restart           (no proofs — extracted)
Safety.v   buffer algebra, CInv/MInv, the prefix theorem, recovery, bounds
Extract.v  Extraction Language OCaml
```

`Api`/`Order`/`Exec` use `Set Implicit Arguments`; `Safety` uses
`Unset Implicit Arguments` so record literals and lemma arguments are
explicit where the proofs need them.

## The order

`entry_lt ((c1,r1)) ((c2,r2))` is `r1.ts < r2.ts`, or equal timestamps with
`c1 = A` and `c2 = B`. `entry_lt_spec` links the boolean to the proposition
`entry_lt_prop`; `entry_lt_tot` shows it is total on *comparable* entries
(different timestamp or different channel), which the input contract
guarantees for co-pending readings.

## The offline merge

`merge_fuel f l1 l2` matches `f` **last**, after both lists, so
`merge_fuel f [] l = l` holds definitionally; `merge_e l1 l2` supplies
`length l1 + length l2` as fuel. `merge_e_sorted` shows the merge of two
sorted, cross-comparable entry lists is sorted (`SortedE`), using
`AllLt_merge` and `entry_lt_trans`.

## The executable protocol

Each `CState` carries `c_gen` (epoch), `c_wm` (accepted watermark), `c_tail`
(last emitted timestamp), `c_pend` (pending readings, strictly increasing),
`c_last` (last received timestamp for the strict-increase check) and
`c_stop` (final watermark, set only by an explicit stop). `accept_data` and
`accept_marker` are total functions returning `option`; every `None` path
leaves the state untouched, which `step_error` records.

`can_emit st c r` is the *safety* predicate: the future of the other channel
cannot produce an entry that must precede `(c, r)`. If the other channel has
stopped it is unconditionally safe; otherwise readings at or above that
channel's watermark may still arrive, and the A-before-B tie rule closes the
interval. `drain` repeatedly pops the smaller safe head.

## Key proof: the published prefix is the offline-merge prefix

`emit_step_spec` shows that popping the chosen head `e` satisfies
`merge_e (PA st) (PB st) = e :: merge_e (PA st') (PB st')` and does not touch
`st_out`. Induction over the fuel of `drain` then gives `drain_spec`:

```
st_out (drain n st) = st_out st ++ out
merge_e (PA st) (PB st) = out ++ merge_e (PA (drain n st)) (PB (drain n st))
```

This is the heart of "every confirmed prefix agrees with the offline merge":
what is published is exactly a prefix, and the buffers that remain merge to
the matched suffix.

`emit_step_MInv`/`drain_MInv` show the channel invariant survives emission
(the popped head is below `c_last` because the buffer is strictly sorted, and
the new tail `max_ts c_tail r.ts` stays below every remaining pending
timestamp). `accept_data_inv` shows acceptance preserves it, and
`accept_data_pend` shows acceptance appends to the per-channel log.

## Restart and rejection

`restart` bumps `c_gen` only when it strictly increases; it keeps `st_out`,
`c_pend`, `c_tail`, `c_last`, `c_wm`. `restart_no_duplicate` records that
`st_out` and both buffers are unchanged, so a replay after a restart cannot
duplicate an entry. `rejection_keeps_prefix` records that any rejected event
leaves `st_out` (and the state) unchanged, so a wrong announcement is
recoverable: the caller simply retries with a correct watermark.

## Progress announcements release blocked readings

`tick_releases_A` / `tick_releases_B`: after a channel accepts a watermark
`w`, a reading on the other channel with timestamp `<= w` (A) or `< w` (B) is
`can_emit`-safe. This is the formal content of "a legal progress announcement
releases previously-blocked valid readings".

## Backpressure

`in_flight_bound`: after every accepted reading, `size c_pend <= 64`.
`full_buffer_backpressures`: if the buffer is already full and every other
check would pass, `accept_data` returns `None`, which the protocol reports as
`eFull`. The producer must therefore back off.

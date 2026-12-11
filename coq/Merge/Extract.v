(** * Merge/Extract.v — extraction entry point

    Extracts the executable layer ([Merge/Exec.v]) to OCaml.  Only the
    *executable* definitions are extracted: the proofs in [Merge/Safety.v]
    are erased, and no proof term influences the generated code.

    [ExtrOcamlNatInt] maps [nat] to the OCaml [int], so a million-event run
    is cheap.  Natural-number literals in the checker must stay below
    [max_int] (2^62-1 on 64-bit OCaml); all timestamps here are far below
    that.

    Windows / POSIX command:

        coqc -Q . "" Merge/Extract.v

    This writes [merge.ml] into the *current working directory*. *)

From Coq Require Import Extraction ExtrOcamlNatInt.
From Merge Require Import Api Order Exec.

Extraction Language OCaml.

Extraction "merge.ml"
  Chan Reading CState MState Error Event Outcome
  get set other size insert can_emit pop_emit emit_step drain
  accept_data accept_marker data_error marker_error err_msg
  step_on run step restart init_c init_state cap.

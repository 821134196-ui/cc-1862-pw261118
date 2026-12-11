#!/bin/sh
# check-all.sh — one-shot reproducibility check used by CI / reviewers.
set -eu
cd "$(dirname "$0")/.."
echo "Coq:    $(command -v coqc) $(coqc --version | head -1)"
echo "OCaml:  $(command -v ocamlopt) $(ocamlopt -version)"
exec bash ./scripts/build.sh "$@"

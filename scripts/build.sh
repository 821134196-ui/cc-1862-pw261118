# build.sh — POSIX shell build for Linux/macOS (WSL is fine).

set -euo pipefail
cd "$(dirname "$0")/.."
ROOT="$(pwd)"
COQ="$ROOT/coq"
RT="$ROOT/runtime"

echo "== 1/3  Coq proof check (coq/Merge/*.v) =="
cd "$COQ"
coqc -Q . "" Merge/Api.v
coqc -Q . "" Merge/Order.v
coqc -Q . "" Merge/Exec.v
coqc -Q . "" Merge/Safety.v
coqc -Q . "" Merge/Extract.v

echo "== 2/3  extraction produced merge.ml =="
cp "$COQ/merge.ml" "$RT/merge.ml"
cp "$ROOT/samples/"*.csv "$RT/" 2>/dev/null || true

echo "== 3/3  build and run the checker =="
cd "$RT"
ocamlopt merge.ml check.ml -o check
./check "$@"

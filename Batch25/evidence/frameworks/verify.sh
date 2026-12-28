#!/usr/bin/env bash
# Usage: PATH=/pinned/lean/bin:$PATH ./verify.sh /path/to/pinned/mathlib/project
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
project="${1:?Provide existing Lean 4.19.0 Lake project with mathlib c44e0c8}"
cd "$project"
export LEAN_NUM_THREADS=1
lean --version
mkdir -p "$here/recheck_logs"
for f in "$here"/modules/*.lean; do
  name="$(basename "$f" .lean)"
  lake env lean -DwarningAsError=true "$f" > "$here/recheck_logs/$name.log" 2>&1
  if grep -E 'sorryAx|error:|warning:|Lean\.ofReduceBool' "$here/recheck_logs/$name.log"; then exit 1; fi
  printf 'PASS %s\n' "$name"
done

#!/usr/bin/env bash
# Reproduce each individual theorem's kernel check and print its axiom report.
set -euo pipefail
cd "$(dirname "$0")"
while IFS= read -r -d '' file; do
  echo "=== $file ==="
  output=$(lake env lean -DwarningAsError=true "$file" 2>&1) || { printf '%s\n' "$output"; exit 1; }
  printf '%s\n' "$output"
  if grep -E 'declaration uses.*sorry|sorryAx|Lean\.ofReduceBool' <<<"$output"; then
    echo "Unexpected proof axiom or placeholder: $file" >&2; exit 1
  fi
  if ! grep -Eq 'depends on axioms|does not depend on any axioms' <<<"$output"; then
    echo "Missing axiom audit: $file" >&2; exit 1
  fi
  python3 -c 'import re,sys; s=sys.stdin.read(); allowed={"propext","Classical.choice","Quot.sound"}; reports=re.findall(r"depends on axioms: \[([^\]]*)\]",s); bad={a.strip() for r in reports for a in r.split(",") if a.strip()}-allowed; assert not bad, f"Unexpected axioms: {bad}"' <<<"$output"
done < <(find LeanMathProofs Errata -type f -name '*.lean' -print0)
echo 'All individual proof checks passed.'
python3 generate_topics.py . --check

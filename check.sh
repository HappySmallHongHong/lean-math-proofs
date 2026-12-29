#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lake --wfail build
while IFS= read -r -d '' file; do
  echo "=== $file ==="
  output=$(lake env lean -DwarningAsError=true "$file" 2>&1) || { printf '%s\n' "$output"; exit 1; }
  printf '%s\n' "$output"
  if grep -E 'declaration uses.*sorry|sorryAx|Lean\.ofReduceBool|warning:|error:' <<<"$output"; then exit 1; fi
  if ! grep -Eq 'depends on axioms|does not depend on any axioms' <<<"$output"; then exit 1; fi
  python3 -c 'import re,sys;s=sys.stdin.read();a={"propext","Classical.choice","Quot.sound"};assert {x.strip() for r in re.findall(r"depends on axioms: \[([^\]]*)\]",s) for x in r.split(",") if x.strip()}<=a' <<<"$output"
done < <(find LeanMathProofs Errata QualityAudit -type f -name '*.lean' -print0)
python3 generate_catalog.py . --check
python3 generate_topics.py . --check
python3 generate_numbered.py --check
echo 'All fresh numeric proof checks passed.'

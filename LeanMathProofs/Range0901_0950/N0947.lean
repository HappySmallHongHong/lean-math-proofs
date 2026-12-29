import Mathlib.Tactic
/-! Andy Liu, Heaven and Earth, Mathematics Competitions 25(2) (2012), Earthly P10. -/
namespace LeanMathProofs.Range0901_0950.N0947
open Finset
def candidates := (Finset.range 100).filter (fun t => 36 ∣ 34500+t)
theorem exact_suffixes : candidates = {24,60,96} := by decide +kernel
theorem average : (∑ k ∈ candidates, (34500+k))=34560*candidates.card ∧ candidates.card=3 := by
  rw [exact_suffixes]
  decide +kernel
#print axioms exact_suffixes
#print axioms average
end LeanMathProofs.Range0901_0950.N0947

import Mathlib.Tactic
namespace LeanMathProofs.Range1201_1250.N1234
/-! CMS COMC 1998 A7. Label distinguishable envelopes 0..9: five A, three B, two C.
The remaining three are a uniform 3-subset. Count sorted distinct triples. -/
abbrev Triple := Fin 10 × Fin 10 × Fin 10
def sorted (t : Triple) : Bool := decide (t.1<t.2.1 ∧ t.2.1<t.2.2)
def good (t : Triple) : Bool :=
    decide (t.1.val<5 ∧ 5≤t.2.1.val ∧ t.2.1.val<8 ∧ 8≤t.2.2.val)
def allOutcomes : Finset Triple := Finset.univ.filter (fun t => sorted t=true)
def successes : Finset Triple := allOutcomes.filter (fun t => good t=true)
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
theorem counts : allOutcomes.card=120 ∧ successes.card=30 := by decide
theorem probability : (successes.card:ℚ)/allOutcomes.card=1/4 := by
  rw [counts.1,counts.2]
  norm_num
#print axioms counts
#print axioms probability
end LeanMathProofs.Range1201_1250.N1234

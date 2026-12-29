import Mathlib.Data.List.Nodup
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.Rat.Defs
/-! CEMC 2023 Hypatia Q4(b). Four independent uniform draws in 1..9.
Enumerate ordered outcomes exactly once and check the divisibility event.
Probability in the equal-weight finite model is favorable/total. -/
namespace LeanMathProofs.Range0751_0800.N0785
def digits : List ℕ := (List.range 9).map (·+1)
def outcomes : List (ℕ × ℕ × ℕ × ℕ) := digits.product (digits.product (digits.product digits))
def good := outcomes.filter fun t =>
  decide (5 ∣ t.1*t.2.1*t.2.2.1*t.2.2.2 ∧ ¬ 7 ∣ t.1*t.2.1*t.2.2.1*t.2.2.2)

theorem digits_exact (d : ℕ) : d∈digits ↔ 1≤d ∧ d≤9 := by
  simp [digits]
  constructor
  · rintro ⟨x,hx,rfl⟩
    omega
  · intro h
    exact ⟨d-1,by omega,by omega⟩
theorem outcomes_exact (a b c d : ℕ) : (a,b,c,d)∈outcomes ↔
    (1≤a ∧ a≤9) ∧ (1≤b ∧ b≤9) ∧ (1≤c ∧ c≤9) ∧ (1≤d ∧ d≤9) := by
  simp [outcomes,digits_exact]
theorem outcomes_nodup : outcomes.Nodup := by
  unfold outcomes
  have hd : digits.Nodup := by decide
  exact hd.product (hd.product (hd.product hd))
theorem total : outcomes.length=6561 := by
  change (digits ×ˢ digits ×ˢ digits ×ˢ digits).length=6561
  rw [List.length_product,List.length_product,List.length_product]
  decide

def countFirst (a : ℕ) : ℕ :=
  ((digits.product (digits.product digits)).filter fun t =>
    decide (5 ∣ a*t.1*t.2.1*t.2.2 ∧ ¬ 7 ∣ a*t.1*t.2.1*t.2.2)).length
theorem favorable_partition : good.length = (digits.map countFirst).sum := by
  unfold good outcomes countFirst
  change ((digits.flatMap (fun a => (digits.product (digits.product digits)).map
    (fun t => (a,t)))).filter _).length = _
  rw [List.filter_flatMap,List.length_flatMap]
  simp only [List.filter_map,List.length_map,Function.comp_def]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem favorable : good.length=1695 := by
  rw [favorable_partition]
  decide
theorem answer : good.length*2187 = outcomes.length*565 := by
  rw [favorable,total]
#print axioms digits_exact
#print axioms outcomes_exact
#print axioms outcomes_nodup
#print axioms total
#print axioms favorable_partition
#print axioms favorable
#print axioms answer
end LeanMathProofs.Range0751_0800.N0785

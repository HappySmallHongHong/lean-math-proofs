import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
namespace LeanMathProofs.Range0201_0250.N0225
-- k is the number of digits minus one; 10^k is the leading place.
def Rotates (n k : ℕ) : Prop :=
    0<n ∧ 10^k≤n ∧ n<10^(k+1) ∧ (n%10)*10^k+n/10=4*n
theorem witness : Rotates 102564 5 := by norm_num [Rotates]
theorem minimum (n k : ℕ) (h : Rotates n k) : 102564≤n := by
  obtain ⟨hn,hlo,hhi,he⟩ := h
  by_contra hbad
  have hk : k<6 := by
    by_contra h'
    have hpow : 10^6 ≤ 10^k := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at hpow
    omega
  interval_cases k <;> norm_num at hlo hhi he <;> omega
end LeanMathProofs.Range0201_0250.N0225
#print axioms LeanMathProofs.Range0201_0250.N0225.witness
#print axioms LeanMathProofs.Range0201_0250.N0225.minimum

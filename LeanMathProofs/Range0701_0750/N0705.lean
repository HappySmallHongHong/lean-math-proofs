import Mathlib.Tactic
namespace LeanMathProofs.Range0701_0750.N0705
theorem sum_value (a b c N : ℕ) (h : N=5*a+3*b+5*c)
    (h' : N=4*a+5*b+4*c) (lo : 131≤N) (hi : N≤150) : a+b+c=33 := by omega
theorem witness : ∃ a b c N : ℕ, 0<a ∧ 0<b ∧ 0<c ∧
    a≠b ∧ a≠c ∧ b≠c ∧ N≠a ∧ N≠b ∧ N≠c ∧
    N=5*a+3*b+5*c ∧ N=4*a+5*b+4*c ∧ 131<N ∧ N<150 := by
  exact ⟨10,11,12,143,by decide⟩
#print axioms sum_value
#print axioms witness
end LeanMathProofs.Range0701_0750.N0705

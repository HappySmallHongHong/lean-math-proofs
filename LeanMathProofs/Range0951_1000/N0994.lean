import Mathlib.Tactic
/-! CMS COMC 2025 B2, official p.8 (PDF p.9).
https://cms.math.ca/wp-content/uploads/2026/03/COMC2025-official-solutions-final.pdf#page=9
Nonnegative k, integral photo counts, first k/5 and second 3/11 of total, third 558. -/
namespace LeanMathProofs.Range0951_1000.N0994
def feasible (N k a b : ℕ) : Prop := 5*a=k*N ∧ 11*b=3*N ∧ a+b+558=N
theorem classification (N k a b : ℕ) :
    feasible N k a b ↔ N=1705 ∧ k=2 ∧ a=682 ∧ b=465 := by
  constructor
  · rintro ⟨ha,hb,hN⟩
    have hpos : 0<N := by omega
    have hc : k*N+3*N≤5*N+3*N := by
      have : a≤N := by omega
      nlinarith
    have hk : k≤3 := by
      by_contra! h
      have hh := Nat.mul_le_mul_right N h
      nlinarith
    interval_cases k <;> omega
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    norm_num [feasible]
#print axioms classification
end LeanMathProofs.Range0951_1000.N0994

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

namespace LeanMathProofs.Range0401_0450.N0419

theorem factorial_solution (n : ℕ) : 25 ∣ n.factorial + 1 ↔ n = 4 := by
  constructor
  · intro h
    have hlt : n<5 := by
      by_contra! hge
      have h5 : 5 ∣ n.factorial := Nat.dvd_factorial (by decide) hge
      have h5' : 5 ∣ n.factorial+1 := dvd_trans (by decide : 5 ∣ 25) h
      have hbad : 5 ∣ 1 := by
        exact (Nat.dvd_add_iff_right h5).mpr h5'
      norm_num at hbad
    interval_cases n <;> norm_num [Nat.factorial] at h ⊢
  · rintro rfl; decide

theorem symmetric_divisibility (x y : ℤ) (h : 3 ∣ x+2*y) : 3 ∣ y+2*x := by
  obtain ⟨k,hk⟩ := h
  exact ⟨x+y-k, by omega⟩

#print axioms factorial_solution
#print axioms symmetric_divisibility
end LeanMathProofs.Range0401_0450.N0419

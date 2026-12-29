import Mathlib.Tactic

namespace LeanMathProofs.Range0501_0550.N0531

theorem solutions (n : ℤ) :
    2*n+1 ∣ n^3-3*n+2 ↔
    n = -14 ∨ n = -5 ∨ n = -2 ∨ n = -1 ∨ n=0 ∨ n=1 ∨ n=4 ∨ n=13 := by
  constructor
  · rintro ⟨k,hk⟩
    have hf : (2*n+1)*(8*k-(4*n^2-2*n-11))=27 := by linear_combination -8*hk
    have hdiv : (2*n+1) ∣ (27:ℤ) := ⟨_,hf.symm⟩
    have hab := Int.natAbs_dvd_natAbs.mpr hdiv
    have hbound : (2*n+1).natAbs≤27 := Nat.le_of_dvd (by decide) hab
    have hn1 : -14≤n := by omega
    have hn2 : n≤13 := by omega
    interval_cases n <;> norm_num at hdiv ⊢
  · rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> decide

#print axioms solutions
end LeanMathProofs.Range0501_0550.N0531

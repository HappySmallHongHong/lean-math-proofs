import Mathlib.Tactic
namespace LeanMathProofs.Range1201_1250.N1224
/-! CMS COMC 1996 A4. Minimum positive n with n³+2n² equal to an odd square.
The candidate n=7, witness m=21. Lower values bounded explicitly. -/
theorem lower_bound (n m : ℕ) (hn : 0<n)
    (hm : m%2=1) (eq : n^3+2*n^2=m^2) : 7≤n := by
  by_contra! h
  have hm' : m≤18 := by
    have h1 : n^2≤36 := Nat.pow_le_pow_left (show n ≤ 6 by omega) 2
    have h2 : n^3≤216 := Nat.pow_le_pow_left (show n ≤ 6 by omega) 3
    by_contra! hh
    nlinarith [Nat.pow_le_pow_left (show 19≤m by omega) 2]
  interval_cases n <;> interval_cases m <;> norm_num at hm eq
theorem attain : ∃ m : ℕ, m%2=1 ∧ 7^3+2*7^2=m^2 := by
  exact ⟨21,by decide,by decide⟩
#print axioms lower_bound
#print axioms attain
end LeanMathProofs.Range1201_1250.N1224

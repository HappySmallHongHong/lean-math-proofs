import Mathlib

open scoped BigOperators
namespace LeanMathProofs.Range1501_1550.N1550

-- Khovanova et al., JIS 29 (2026), theorem 8, elimination rank E(N).
theorem dealing_rank (E : ℕ→ℕ)
    (hodd : ∀ m, E (2*m+1)=m+1)
    (heven : ∀ m, E (2*m)=m+E m)
    (a r : ℕ) :
    E (2^a*(2*r+1)) = 2^a*(2*r+1)-r := by
  induction a with
  | zero => simp [hodd]; omega
  | succ a ih =>
    rw [pow_succ, show 2^a*2*(2*r+1)=2*(2^a*(2*r+1)) by ring, heven,ih]
    have hp : 0 < 2^a := by positivity
    have hh : r ≤ 2^a*(2*r+1) := by
      have := Nat.mul_le_mul_right (2*r+1) (show 1≤2^a by omega)
      omega
    omega

#print axioms dealing_rank

end LeanMathProofs.Range1501_1550.N1550

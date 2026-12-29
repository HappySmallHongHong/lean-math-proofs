import Mathlib

namespace LeanMathProofs.Range1501_1550.N1529

/-- Zero-based lists (index zero corresponds to the first term). -/
def jia : ℕ → ℤ
  | 0 => 53
  | n+1 => 3*(jia n)-3
def karim : ℕ → ℤ
  | 0 => 53
  | n+1 => 3*((karim n)-3)

theorem difference (n : ℕ) : jia n-karim n = (3:ℤ)^(n+1)-3 := by
  induction n with
  | zero => norm_num [jia,karim]
  | succ n ih =>
    simp only [jia,karim]
    rw [show n+1+1=(n+1)+1 by omega,pow_succ]
    linarith

theorem unique_index (n : ℕ) : jia n-karim n=2184 ↔ n=6 := by
  rw [difference]
  constructor
  · intro h
    have hp : (3:ℤ)^(n+1) = (3:ℤ)^7 := by norm_num; linarith
    have h' := (pow_right_injective₀ (show (0:ℤ)<3 by norm_num) (show (3:ℤ)≠1 by norm_num)) hp
    omega
  · rintro rfl
    norm_num
#print axioms difference
#print axioms unique_index

end LeanMathProofs.Range1501_1550.N1529

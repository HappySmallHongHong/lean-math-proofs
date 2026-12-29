import Mathlib

/- CMS CLMC2025 B2. Fictional balances 100000·0.9^n and 100·1.8^n cross after ten years (2035).
   Exact contest arithmetic, no real financial recommendation. Official solution numbers this Q7. -/

namespace LeanMathProofs.Range1601_1650.N1650
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem threshold (n : ℕ) : (100:ℝ)*(9/5)^n > 100000*(9/10)^n ↔ 10≤n := by
  have hpos : 0 < ((9/10:ℝ)^n) := pow_pos (by norm_num) _
  have h : (9/5:ℝ)^n=(2:ℝ)^n*(9/10:ℝ)^n := by rw [←mul_pow]; norm_num
  rw [h]
  have h' : (100:ℝ)*(2:ℝ)^n*(9/10:ℝ)^n > 100000*(9/10:ℝ)^n ↔ (100:ℝ)*(2:ℝ)^n > 100000 := by exact (mul_lt_mul_right hpos)
  rw [←mul_assoc,h']
  constructor
  · intro H
    by_contra! hn
    have hp : (2:ℝ)^n ≤ 2^9 := pow_le_pow_right₀ (by norm_num) (by omega)
    norm_num at hp; linarith
  · intro hn
    have hp : (2:ℝ)^10 ≤ 2^n := pow_le_pow_right₀ (by norm_num) hn
    norm_num at hp; linarith

#print axioms threshold
end LeanMathProofs.Range1601_1650.N1650

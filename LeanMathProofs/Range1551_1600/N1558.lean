import Mathlib

open scoped BigOperators
namespace LeanMathProofs.Range1551_1600.N1558

-- Omar, DML 18 (2026), Table 1.1 / Corollary 1.1, exact c=17,t=48 witness.
theorem integerCertificate :
    Nat.factorial 48 * 15^17 * 25^48 < (17*72)^48 := by norm_num [Nat.factorial]
theorem rationalCertificate :
    (Nat.factorial 48 : ℚ) * 15^17 < ((17:ℚ)*72/25)^48 := by
  norm_num [Nat.factorial]
theorem positiveRootBound (x : ℝ) (_hx : 0 ≤ x) (hpow:x^48 = (Nat.factorial 48:ℝ)*15^17) :
    x/17 < 72/25 := by
  have hi : (Nat.factorial 48:ℝ)*15^17 < ((17:ℝ)*72/25)^48 := by
    norm_num [Nat.factorial]
  have hp : x < (17:ℝ)*72/25 := by
    by_contra! h
    have hm := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤17*72/25) h 48
    rw [hpow] at hm
    linarith
  linarith

theorem explicitOmarBound :
    ((Nat.factorial 48:ℝ)^((1:ℝ)/48) * (15:ℝ)^((17:ℝ)/48))/17 < 72/25 := by
  apply positiveRootBound _ (by positivity)
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ Nat.factorial 48),
      ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 15)]
  norm_num [Real.rpow_natCast]

#print axioms integerCertificate
#print axioms rationalCertificate
#print axioms positiveRootBound
#print axioms explicitOmarBound

end LeanMathProofs.Range1551_1600.N1558

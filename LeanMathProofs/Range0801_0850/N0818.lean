import Mathlib.Tactic
import Mathlib.Data.Nat.Factorial.Basic
/-! COMC 2019 B2, CMS official p.4, https://cms.math.ca/wp-content/uploads/2024/06/comc2019-official-solutions-en.pdf#page=4. -/
namespace LeanMathProofs.Range0801_0850.N0818
theorem max_exponent (n : ℕ) (h : (Nat.factorial 5)^n ∣ (Nat.factorial 50)) : n ≤ 12 := by
  by_contra! hn
  have hp : (Nat.factorial 5)^13 ∣ (Nat.factorial 5)^n := pow_dvd_pow _ (by omega)
  have he : (Nat.factorial 5)^13 ∣ (Nat.factorial 50) := dvd_trans hp h
  exact (by decide : ¬ (Nat.factorial 5)^13 ∣ (Nat.factorial 50)) he
theorem attained : (Nat.factorial 5)^12 ∣ (Nat.factorial 50) := by decide
theorem integer_upper (z : ℤ) (h : ∃ k : ℤ, (Nat.factorial 50 : ℚ) /
    ((Nat.factorial 5 : ℚ)^z) = k) : z≤12 := by
  by_cases hz : z<0
  · omega
  obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hz)
  obtain ⟨k,hk⟩ := h
  rw [zpow_natCast] at hk
  have hpos : 0 < (Nat.factorial 50 : ℚ) / (Nat.factorial 5 : ℚ)^n := by positivity
  have hk0 : 0≤k := by exact_mod_cast (show (0:ℚ)≤k by linarith)
  obtain ⟨m,rfl⟩ := Int.eq_ofNat_of_zero_le hk0
  have he := (div_eq_iff (by positivity : (Nat.factorial 5 : ℚ)^n ≠ 0)).mp hk
  have he' : Nat.factorial 50 = m*(Nat.factorial 5)^n := by exact_mod_cast he
  have hd : (Nat.factorial 5)^n ∣ Nat.factorial 50 := ⟨m,by simpa [Nat.mul_comm] using he'⟩
  exact_mod_cast max_exponent n hd
#print axioms integer_upper
#print axioms max_exponent
#print axioms attained
end LeanMathProofs.Range0801_0850.N0818

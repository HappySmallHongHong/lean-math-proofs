import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
namespace LeanMathProofs.Range0801_0850.N0825
theorem divisible (n : ℤ) : (24:ℤ) ∣ n^5-n^3 := by
  have h : ∀ x : ZMod 24, x^5-x^3=0 := by decide +kernel
  have hh := h (n : ZMod 24)
  rw [← Int.cast_pow,← Int.cast_pow,← Int.cast_sub] at hh
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hh
theorem greatest (d : ℕ) (hd : ∀ n : ℤ, 0<n → (d:ℤ) ∣ n^5-n^3) : d≤24 := by
  have h := hd 2 (by norm_num)
  norm_num at h
  exact Int.ofNat_le.mp (Int.le_of_dvd (by norm_num) h)
#print axioms divisible
#print axioms greatest
end LeanMathProofs.Range0801_0850.N0825

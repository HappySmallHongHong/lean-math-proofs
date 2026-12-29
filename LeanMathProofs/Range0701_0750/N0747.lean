import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
namespace LeanMathProofs.Range0701_0750.N0747
theorem power_mod (n : ℕ) : (25:ZMod 48)^n=1+24*n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ,ih,Nat.cast_succ]
    have h : (24:ZMod 48)*25=24 := by decide
    calc
      (1+24*(n:ZMod 48))*25 = 25+(24*25)*n := by ring
      _ = 1+24*((n:ZMod 48)+1) := by rw [h]; ring
theorem divides (n : ℕ) : (48:ℤ) ∣ (25:ℤ)^n-72*n-1 := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  push_cast
  rw [power_mod]
  have h : (72:ZMod 48)=24 := by decide
  rw [h]; ring
theorem greatest (M : ℕ) (h : ∀ n : ℕ, 0<n → (M:ℤ) ∣ (25:ℤ)^n-72*n-1) : M≤48 := by
  have hh := h 1 (by decide)
  norm_num at hh
  have h2 : (M:ℤ) ∣ 48 := by simpa using dvd_neg.mpr hh
  exact Int.ofNat_le.mp (Int.le_of_dvd (by norm_num) h2)
#print axioms power_mod
#print axioms divides
#print axioms greatest
end LeanMathProofs.Range0701_0750.N0747

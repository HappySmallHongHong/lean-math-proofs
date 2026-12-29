import Mathlib.Tactic

namespace LeanMathProofs.Range1301_1350.N1340
-- She, Integers 25 (2025), A103, Lemma 4, p.3.
private theorem gcdCongr (a b c k : ℤ) (h : b = a*k+c) :
    Int.gcd a b = Int.gcd a c := by
  apply Nat.dvd_antisymm
  · have ha : (Int.gcd a b : ℤ) ∣ a := Int.gcd_dvd_left
    have hb : (Int.gcd a b : ℤ) ∣ b := Int.gcd_dvd_right
    have hc : (Int.gcd a b : ℤ) ∣ c := by
      have H := dvd_sub hb (dvd_mul_of_dvd_left ha k)
      convert H using 1; linarith
    exact_mod_cast (Int.dvd_coe_gcd ha hc)
  · have ha : (Int.gcd a c : ℤ) ∣ a := Int.gcd_dvd_left
    have hc : (Int.gcd a c : ℤ) ∣ c := Int.gcd_dvd_right
    have hb : (Int.gcd a c : ℤ) ∣ b := h ▸ dvd_add (dvd_mul_of_dvd_left ha k) hc
    exact_mod_cast (Int.dvd_coe_gcd ha hb)
theorem solution (x : ℤ) :
  Int.gcd (x-1) (x^2+x+1) = Int.gcd (x-1) 3 ∧
  Int.gcd (x+1) (x^2-x+1) = Int.gcd (x+1) 3 := by
  exact ⟨gcdCongr _ _ _ (x+2) (by ring), gcdCongr _ _ _ (x-2) (by ring)⟩
#print axioms solution
end LeanMathProofs.Range1301_1350.N1340

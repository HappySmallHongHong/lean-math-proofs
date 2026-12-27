import Mathlib.Tactic
namespace COMC1997A4
/-! CMS COMC 1997 A4. Sort the three positive distinct digits a<b<c.
Sum of the six two-digit ordered arrangements is 484. Full classification. -/
theorem classify (a b c : ℕ) (ha : 0<a) (hab : a<b) (hbc : b<c) (hc : c≤9) :
    (10*a+b)+(10*a+c)+(10*b+a)+(10*b+c)+(10*c+a)+(10*c+b)=484 ↔
      (a=5 ∧ b=8 ∧ c=9) ∨ (a=6 ∧ b=7 ∧ c=9) := by omega
#print axioms classify
end COMC1997A4

import Mathlib.Tactic
/-! CMS COMC 2004 B2(c), official solutions p.13. A single local printed
coefficient is missing in the first alternative after T=0 or T=8:
x²−x−c=0 rather than x²−4x−c=0. The immediately following derivation
uses the correct coefficient; the final answer is unchanged.
https://cms.math.ca/wp-content/uploads/2024/06/comc2004-official-solutions-en.pdf#page=13 -/
namespace Batch21.Errata.COMC2004B2cCoefficientErratum
theorem correct (x c : ℝ) :
  (x^2-4*x-c=0 ∨ x^2-4*x-c=8) ↔ (x-2)^2=c+4 ∨ (x-2)^2=c+12 := by
  constructor <;> rintro (h|h)
  · left;nlinarith
  · right;nlinarith
  · left;nlinarith
  · right;nlinarith
theorem printed_counterexample :
  ((2:ℝ)^2-4*2-(-4)=0 ∨ (2:ℝ)^2-4*2-(-4)=8) ∧
    ¬((2:ℝ)^2-2-(-4)=0 ∨ (2:ℝ)^2-4*2-(-4)=8) := by norm_num
#print axioms correct
#print axioms printed_counterexample
end Batch21.Errata.COMC2004B2cCoefficientErratum

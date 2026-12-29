import Mathlib.Tactic

namespace LeanMathProofs.Range1301_1350.N1329
/-! UKMT Maclaurin2022 question 1. Fruit initial water percent m; loses (m−5)% of water and residual water equals dry matter (50% wet fraction).
Primary source: https://ukmt.org.uk/wp-content/uploads/2023/08/Maclaurin_2022_paper.pdf#page=3 -/
theorem classify (m : ℝ) (hm : 5≤m) (hm' : m≤100) :
    m*(105-m)=100*(100-m) ↔ m=80 := by
  constructor
  · intro h
    have hf : (m-80)*(m-125)=0 := by nlinarith only [h]
    rcases mul_eq_zero.mp hf with h|h <;> linarith
  · rintro rfl; norm_num
#print axioms classify
end LeanMathProofs.Range1301_1350.N1329

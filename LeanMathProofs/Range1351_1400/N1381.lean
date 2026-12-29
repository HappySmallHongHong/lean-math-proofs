import Mathlib.Tactic

namespace LeanMathProofs.Range1351_1400.N1381
/-! UKMT Maclaurin2024 Q5. Similar right triangles short sides a,b (smaller) and a+1,b+5 (larger). Similarity matches proportional legs, or swaps matching when orientation reversed; both increase named legs. Area difference 8.
Official problem: https://ukmt.org.uk/wp-content/uploads/2024/03/Maclaurin-Mathematical-Olympiad-2024-Question-Paper-1.pdf#page=3 -/
theorem classify (a b : ℝ) (_ha : 0<a) (hb : 0<b)
    (harea : (a+1)*(b+5)-a*b=16)
    (hsim : (a+1)*b=(b+5)*a ∨ (a+1)*a=(b+5)*b) :
    (a=11/10 ∧ b=11/2) ∨ (a=2 ∧ b=1) := by
  have hlin : 5*a+b=11 := by nlinarith only [harea]
  rcases hsim with h|h
  · left; constructor <;> nlinarith only [h,hlin]
  · right
    have hb' : b=11-5*a := by linarith
    rw [hb'] at h
    have hf : (a-2)*(a-11/3)=0 := by nlinarith only [h]
    rcases mul_eq_zero.mp hf with h0|h0 <;> constructor <;> linarith
theorem attainable :
    ((11/10:ℝ)+1)*((11/2:ℝ)+5)-(11/10)*(11/2)=16 ∧
    ((11/10:ℝ)+1)*(11/2)=((11/2)+5)*(11/10) ∧
    ((2:ℝ)+1)*(1+5)-2*1=16 ∧ ((2:ℝ)+1)*2=(1+5)*1 := by norm_num
#print axioms attainable
#print axioms classify
end LeanMathProofs.Range1351_1400.N1381

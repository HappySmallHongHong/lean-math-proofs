import Mathlib

namespace LeanMathProofs.Range1451_1500.N1475

-- Affine lines y=m*x+b. The shaded union decomposes into OBE (base OB=13, height 3)
-- and OEC (base OC=7, height 4), joined along OE.
theorem lines_and_region (m b d a : ℝ)
    (hc : 7*m+d=0) (he : 3*m+d=4)
    (hb : -3*3+b=4) (ha : -3*a+b=0) :
    m= -1 ∧ d=7 ∧ b=13 ∧ a=13/3 ∧
      b*3/2+7*4/2=67/2 := by
  have hm : m= -1 := by linarith
  have hd : d=7 := by linarith
  have hh : b=13 := by linarith
  have ha' : a=13/3 := by linarith
  exact ⟨hm,hd,hh,ha',by rw [hh]; norm_num⟩

theorem intercept_witness : (7:ℝ)*(-1)+7=0 ∧ (3:ℝ)*(-1)+7=4 ∧ (-3:ℝ)*3+13=4 ∧ (-3:ℝ)*(13/3)+13=0 := by norm_num

#print axioms lines_and_region
#print axioms intercept_witness

end LeanMathProofs.Range1451_1500.N1475

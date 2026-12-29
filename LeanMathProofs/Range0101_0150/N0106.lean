import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-!
# Euclid 2018 Q8(b)
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2018/2018EuclidContest.html
The inner rectangle is 250 by h, and the outer rectangle is 718 by h.
After rotating the inner rectangle until its vertices touch the four sides,
c and s are the cosine and sine of the acute rotation angle.
The horizontal and vertical bounding-box extents are exact.
-/
namespace LeanMathProofs.Range0101_0150.N0106
def Config (h c s : ℝ) : Prop :=
  0 < h ∧ 0 < c ∧ 0 < s ∧ c^2+s^2=1 ∧ 250*c+h*s=718 ∧
  250*s+h*c=h

theorem outer_height (h c s : ℝ) (hc : Config h c s) : h=1375 := by
  rcases hc with ⟨hh,hc,hs,hunit,hw,hv⟩
  have hclt : c < 1 := by nlinarith [sq_nonneg (c-1), sq_pos_of_pos hs]
  have hhoriz : (718-250*c)*(1-c)=250*s^2 := by
    calc
      _ = (h*s)*(1-c) := by rw [show 718-250*c=h*s by linarith]
      _ = (h*(1-c))*s := by ring
      _ = _ := by rw [show h*(1-c)=250*s by linarith]; ring
  have hfactor : (1-c)*(468-500*c)=0 := by
    nlinarith [hhoriz,hunit]
  have hcval : c=117/125 := by
    rcases mul_eq_zero.mp hfactor with he | he <;> linarith
  have hsval : s=44/125 := by
    have hprod : (s-44/125)*(s+44/125)=0 := by
      rw [hcval] at hunit
      nlinarith
    rcases mul_eq_zero.mp hprod with he | he <;> linarith
  rw [hcval,hsval] at hv
  linarith

theorem attainable : Config 1375 (117/125) (44/125) := by norm_num [Config]
#print axioms outer_height
#print axioms attainable
end LeanMathProofs.Range0101_0150.N0106

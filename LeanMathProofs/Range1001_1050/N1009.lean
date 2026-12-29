import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! CEMC 2011 Galois Q3(d). Orient A=(0,0), B=(0,16), P=(b,16),
T=(2b,16), Q=(2b,q), D=(d,0), R=(d,r).
The collinearity equations express P,Q,D and A,Q,R. -/
namespace LeanMathProofs.Range1001_1050.N1009
theorem equal_lengths (b q d r : ℝ)
    (hb : 0 < b) (_hq : 0 < q) (_hq16 : q < 16)
    (_hd : 2*b < d) (_hr : 0 < r)
    (hpa : b^2+16^2=20^2)
    (hpq : b^2+(16-q)^2=15^2)
    (haq : (2*b)^2+q^2=25^2)
    (hcol1 : (d-b)*(16-q)=16*b)
    (hcol2 : 2*b*r=q*d) :
    (d-2*b)^2+(r-q)^2 = r^2 := by
  have hb' : b=12 := by nlinarith
  rw [hb'] at hpq haq hcol1 hcol2
  have hq' : q=7 := by nlinarith
  rw [hq'] at hcol1 hcol2
  have hd' : d=100/3 := by linarith
  have hr' : r=175/18 := by rw [hd'] at hcol2; linarith
  rw [hb',hq',hd',hr']
  norm_num
#print axioms equal_lengths
end LeanMathProofs.Range1001_1050.N1009

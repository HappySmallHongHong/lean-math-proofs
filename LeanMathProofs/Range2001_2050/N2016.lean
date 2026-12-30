import Mathlib
/- TukeyMedianPolishSingleCell — R stats medpolish.R lines30–41 successive row and column median subtraction
Actual 3×3 additive rows with ordered column levels0,1,2 and arbitrary nonnegative last-cell perturbation, one row/column median subtraction cycle isolates exactly that cell residual. No generic convergence claim.
https://raw.githubusercontent.com/wch/r-source/trunk/src/library/stats/R/medpolish.R -/
namespace LeanMathProofs.Range2001_2050.N2016
def med3 (a b c:ℚ) := a+b+c-min (min a b) c-max (max a b) c
theorem ordered (a b c:ℚ) (h:a≤b) (i:b≤c) : med3 a b c=b := by
  unfold med3
  rw [min_eq_left h,min_eq_left (h.trans i),max_eq_right h,max_eq_right i]
  ring
def row (a b c:ℚ) : ℚ×ℚ×ℚ := let m:=med3 a b c; (a-m,b-m,c-m)
theorem centered_row (r t:ℚ) (ht:0≤t) :
    row r (r+1) (r+2+t)=(-1,0,1+t) := by
  unfold row
  rw [ordered r (r+1) (r+2+t) (by linarith) (by linarith)]
  apply Prod.ext
  · ring
  · apply Prod.ext <;> ring
def residual (u v w t:ℚ) : (ℚ×ℚ×ℚ)×(ℚ×ℚ×ℚ)×(ℚ×ℚ×ℚ) :=
    let a:=row u (u+1) (u+2)
    let b:=row v (v+1) (v+2)
    let c:=row w (w+1) (w+2+t)
    let m1:=med3 a.1 b.1 c.1
    let m2:=med3 a.2.1 b.2.1 c.2.1
    let m3:=med3 a.2.2 b.2.2 c.2.2
    ((a.1-m1,a.2.1-m2,a.2.2-m3),(b.1-m1,b.2.1-m2,b.2.2-m3),(c.1-m1,c.2.1-m2,c.2.2-m3))
theorem one_cell_isolated (u v w t:ℚ) (ht:0≤t) :
    residual u v w t=((0,0,0),(0,0,0),(0,0,t)) := by
  have a:=centered_row u 0 (by norm_num)
  have b:=centered_row v 0 (by norm_num)
  have c:=centered_row w t ht
  simp only [add_zero] at a b
  unfold residual
  rw [a,b,c]
  simp only [Prod.fst,Prod.snd]
  rw [ordered (-1) (-1) (-1) (by norm_num) (by norm_num),ordered 0 0 0 (by norm_num) (by norm_num),
    ordered 1 1 (1+t) (by norm_num) (by linarith)]
  simp
theorem nontrivial_witness : residual 0 3 5 7=((0,0,0),(0,0,0),(0,0,7)) := by
  exact one_cell_isolated 0 3 5 7 (by norm_num)
#print axioms ordered
#print axioms centered_row
#print axioms one_cell_isolated
#print axioms nontrivial_witness
end LeanMathProofs.Range2001_2050.N2016

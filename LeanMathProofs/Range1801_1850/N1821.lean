import Mathlib

/- VariogramTwoEnsemble — Scheuerer Hamill 2015 p1323 Eq3/4
Two coordinates, two-member equal-weight ensembles, variogram score p=2 symmetric unit weights; exact common-shift invariance, zero locus and equal marginal multiset dependence witness.
https://repository.library.noaa.gov/view/noaa/22327/noaa_22327_DS1.pdf -/
set_option autoImplicit false
noncomputable section
namespace LeanMathProofs.Range1801_1850.N1821
def moment (a b c d : ℝ) := ((a-b)^2+(c-d)^2)/2
def score (a b c d y z : ℝ) := 2*((y-z)^2-moment a b c d)^2
theorem translate (a b c d y z t : ℝ) :
 score (a+t) (b+t) (c+t) (d+t) (y+t) (z+t)=score a b c d y z := by unfold score moment; ring
theorem zero_characterization (a b c d y z : ℝ) :
 score a b c d y z = 0 ↔ (y-z)^2=moment a b c d := by
 unfold score
 constructor
 · intro h; have hzero : ((y-z)^2-moment a b c d)^2=0 := by linarith
   exact sub_eq_zero.mp (pow_eq_zero hzero)
 · intro h; rw [h]; ring
theorem dependence_witness :
 moment (-1) (-1) 1 1=0 ∧ moment (-1) 1 1 (-1)=4 ∧
 score (-1) (-1) 1 1 0 0=0 ∧ score (-1) 1 1 (-1) 0 0=32 := by norm_num [moment,score]
theorem same_marginal_multisets :
 ([-1,1] : List ℤ).Perm [-1,1] ∧ ([-1,1] : List ℤ).Perm [1,-1] := by decide
#print axioms translate
#print axioms zero_characterization
#print axioms dependence_witness
#print axioms same_marginal_multisets
end LeanMathProofs.Range1801_1850.N1821

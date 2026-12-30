import Mathlib

/- StuartMaxwellCycleMarginal — statsmodels SquareTable.homogeneity method stuart_maxwell lines692–717
Three-category marginal covariance determinant and positive quadratic form with positive offdiagonal edge totals; actual cyclic asymmetric zero and transitive nonzero toy contingency tables.
https://raw.githubusercontent.com/statsmodels/statsmodels/main/statsmodels/stats/contingency_tables.py -/
set_option autoImplicit false
noncomputable section
namespace LeanMathProofs.Range1851_1900.N1871
def det (x y z : ℝ) := (x+z)*(x+y)-x^2
def score (x y z u v : ℝ) := ((x+y)*u^2+2*x*u*v+(x+z)*v^2)/det x y z
theorem determinant (x y z : ℝ) : det x y z=x*y+x*z+y*z := by unfold det; ring
theorem quadratic_nonnegative (x y z u v : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
 0 ≤ score x y z u v ∧ (score x y z u v=0 ↔ u=0 ∧ v=0) := by
 have hd : 0 < det x y z := by rw [determinant]; positivity
 have he : (x+y)*u^2+2*x*u*v+(x+z)*v^2=x*(u+v)^2+y*u^2+z*v^2 := by ring
 unfold score; rw [he]
 constructor
 · positivity
 · rw [div_eq_zero_iff]
   constructor
   · intro h
     have h0 : x*(u+v)^2+y*u^2+z*v^2=0 := h.resolve_right (ne_of_gt hd)
     have h1 : 0 ≤ x*(u+v)^2 := by positivity
     have h2 : 0 ≤ y*u^2 := by positivity
     have h3 : 0 ≤ z*v^2 := by positivity
     have hu : y*u^2=0 := by linarith
     have hv : z*v^2=0 := by linarith
     exact ⟨by rcases mul_eq_zero.mp hu with h|h <;> simp_all,by rcases mul_eq_zero.mp hv with h|h <;> simp_all⟩
   · rintro ⟨rfl,rfl⟩; left; ring
def cycle : Fin 3 → Fin 3 → ℝ := fun i j => if (j.val+3-i.val)%3=1 then 1 else 0
def transit (i j : Fin 3) : ℝ := if i.val < j.val then 1 else 0
def margins (T : Fin 3 → Fin 3 → ℝ) (i : Fin 3) := ∑ j, (T j i-T i j)
theorem actual_cycle : margins cycle 0=0 ∧ margins cycle 1=0 ∧ cycle 0 1≠cycle 1 0 ∧
 score (cycle 0 1+cycle 1 0) (cycle 1 2+cycle 2 1) (cycle 0 2+cycle 2 0) (margins cycle 0) (margins cycle 1)=0 ∧
 score (transit 0 1+transit 1 0) (transit 1 2+transit 2 1) (transit 0 2+transit 2 0) (margins transit 0) (margins transit 1)=8/3 := by
 have hc0 : margins cycle 0=0 := by unfold margins; rw [Fin.sum_univ_three]; norm_num [cycle]
 have hc1 : margins cycle 1=0 := by unfold margins; rw [Fin.sum_univ_three]; norm_num [cycle]
 have ht0 : margins transit 0= -2 := by unfold margins; rw [Fin.sum_univ_three]; norm_num [transit]
 have ht1 : margins transit 1=0 := by unfold margins; rw [Fin.sum_univ_three]; norm_num [transit]
 norm_num [hc0,hc1,ht0,ht1,cycle,transit,score,det]
#print axioms determinant
#print axioms quadratic_nonnegative
#print axioms actual_cycle
end LeanMathProofs.Range1851_1900.N1871

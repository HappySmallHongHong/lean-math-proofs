import Mathlib

/- QuadeWeightedBlock — NIST Quade Test, Sij and T3
Two-block three-treatment Quade centered weighted profiles: residual quadratic identity, exact aligned/reversed T3 for distinct positive weights, actual rank/range witness.
https://www.itl.nist.gov/div898/software/dataplot/refman1/auxillar/quade.htm -/
set_option autoImplicit false
noncomputable section
namespace LeanMathProofs.Range1801_1850.N1807
def ss (a b c : ℝ) : ℝ := a^2+b^2+c^2
def between (a b c d e f : ℝ) : ℝ := ss (a+d) (b+e) (c+f)/2
def within (a b c d e f : ℝ) : ℝ := ss a b c + ss d e f - between a b c d e f
def score (a b c d e f : ℝ) : ℝ := between a b c d e f / within a b c d e f
theorem residual_identity (a b c d e f : ℝ) :
 within a b c d e f = ss (a-d) (b-e) (c-f)/2 := by unfold within between ss; ring
theorem zero_residual (a b c d e f : ℝ) : within a b c d e f = 0 ↔ a=d ∧ b=e ∧ c=f := by
 rw [residual_identity]; unfold ss
 constructor
 · intro h
   have h1 : a-d=0 := by nlinarith [sq_nonneg (b-e),sq_nonneg (c-f),sq_nonneg (a-d)] 
   have h2 : b-e=0 := by nlinarith [sq_nonneg (a-d),sq_nonneg (c-f),sq_nonneg (b-e)]
   have h3 : c-f=0 := by nlinarith [sq_nonneg (a-d),sq_nonneg (b-e),sq_nonneg (c-f)]
   exact ⟨sub_eq_zero.mp h1,sub_eq_zero.mp h2,sub_eq_zero.mp h3⟩
 · rintro ⟨rfl,rfl,rfl⟩; ring
theorem aligned_and_reversed (u v : ℝ) (hu : 0<u) (hv : 0<v) (hne : u≠v) :
 score (-u) 0 u (-v) 0 v = (u+v)^2/(u-v)^2 ∧
 score (-u) 0 u v 0 (-v) = (u-v)^2/(u+v)^2 ∧ within (-u) 0 u (-v) 0 v ≠ 0 ∧ within (-u) 0 u v 0 (-v) ≠ 0 := by
 have h1 : (u-v)^2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hne)
 have h2 : (u+v)^2 ≠ 0 := pow_ne_zero 2 (ne_of_gt (add_pos hu hv))
 have hba : between (-u) 0 u (-v) 0 v = (u+v)^2 := by unfold between ss; ring
 have hbb : between (-u) 0 u v 0 (-v) = (u-v)^2 := by unfold between ss; ring
 have hwa : within (-u) 0 u (-v) 0 v = (u-v)^2 := by rw [residual_identity]; unfold ss; ring
 have hwb : within (-u) 0 u v 0 (-v) = (u+v)^2 := by rw [residual_identity]; unfold ss; ring
 unfold score; rw [hba,hbb,hwa,hwb]; exact ⟨rfl,rfl,h1,h2⟩
theorem distinct_range_witness :
 score (-1) 0 1 (-2) 0 2 = 9 ∧ score (-1) 0 1 2 0 (-2) = 1/9 ∧
 (2:ℝ)-0 < 4-0 := by norm_num [score,between,within,ss]
def rankScore (x y z : ℝ) : ℝ := (if y<x then 1 else 0)+(if z<x then 1 else 0)-1
def range3 (a b c : ℝ) := max a (max b c)-min a (min b c)
theorem source_rank_witness : 
 rankScore 0 1 2 = -1 ∧ rankScore 1 0 2=0 ∧ rankScore 2 0 1=1 ∧
 rankScore 4 2 0=1 ∧ rankScore 2 4 0=0 ∧ rankScore 0 4 2= -1 ∧ range3 0 1 2<range3 4 2 0 := by
 norm_num [rankScore,range3,max_def,min_def]
#print axioms residual_identity
#print axioms zero_residual
#print axioms aligned_and_reversed
#print axioms distinct_range_witness

#print axioms source_rank_witness
end LeanMathProofs.Range1801_1850.N1807

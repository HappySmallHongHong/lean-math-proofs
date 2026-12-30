import Mathlib

/- MandelConcurrentTable — NIST Dataplot TWO WAY PLOT concurrent model
Balanced two-by-two concurrent row/column mean table; rank-one interaction equivalence for centered table and exact row/column marginal reconstruction.
https://www.itl.nist.gov/div898/software/dataplot/refman1/auxillar/twoway.htm -/
set_option autoImplicit false
noncomputable section
namespace LeanMathProofs.Range1801_1850.N1814
def cell (r c m p : ℝ) := p+(r-p)*(c-p)/(m-p)
theorem row_mean (r c d m p : ℝ) (hcd : c+d=2*m) (hm : m≠p) :
 (cell r c m p+cell r d m p)/2=r := by unfold cell; field_simp [sub_ne_zero.mpr hm]; nlinarith [congrArg (fun x : ℝ => x*(r-p)) hcd]
theorem column_mean (r s c m p : ℝ) (hrs : r+s=2*m) (hm : m≠p) :
 (cell r c m p+cell s c m p)/2=c := by
 have h := row_mean c r s m p hrs hm
 unfold cell at *; convert h using 1; ring
theorem determinant_zero (r s c d m p : ℝ) (hm : m≠p) :
 (cell r c m p-p)*(cell s d m p-p)=(cell r d m p-p)*(cell s c m p-p) := by
 unfold cell; field_simp [sub_ne_zero.mpr hm]; ring
theorem reconstruct (a b c d p : ℝ) (hdet : (a-p)*(d-p)=(b-p)*(c-p)) (hm : (a+b+c+d)/4≠p) :
 a=cell ((a+b)/2) ((a+c)/2) ((a+b+c+d)/4) p := by
 unfold cell
 have hn := sub_ne_zero.mpr hm
 have he : a-p = (((a+b)/2-p)*((a+c)/2-p))/((a+b+c+d)/4-p) := (eq_div_iff hn).2 (by nlinarith [hdet])
 linarith
theorem nonadditive_witness :
 cell 1 1 2 0+cell 3 3 2 0 ≠ cell 1 3 2 0+cell 3 1 2 0 := by norm_num [cell]
#print axioms row_mean
#print axioms column_mean
#print axioms determinant_zero
#print axioms reconstruct
#print axioms nonadditive_witness
end LeanMathProofs.Range1801_1850.N1814

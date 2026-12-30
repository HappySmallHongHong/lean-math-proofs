import Mathlib
/- MarteauTWEDStiffness — Marteau arXiv cs/0703033 §IV, delete-A and match operations, infinite nonempty/empty boundary
Actual abstract two-sample versus one-sample temporal edit recurrence, exact forced finite path under infinite boundary, equal first sample/stamp gives deletion penalty and strict dependence on positive time separation. No real sequence classification.
https://arxiv.org/pdf/cs/0703033 -/
namespace LeanMathProofs.Range1951_2000.N1998
def del (a b s t lam nu : ℚ) := |b-a|+nu*|t-s|+lam
def matchCost (a b c d s t u v nu : ℚ) := |a-c|+|b-d|+nu*(|s-u|+|t-v|)
-- A two-sample versus one-sample finite path: forbidden nonempty/empty boundary.
def oneByOne (a b s t nu : ℚ) := matchCost a 0 b 0 s 0 t 0 nu
def twoByOne (a b c s t u lam nu : ℚ) := oneByOne a c s u nu+del a b s t lam nu
theorem onlyFinitePath (a b s t lam nu : ℚ) :
    twoByOne a b a s t s lam nu=del a b s t lam nu := by
  simp [twoByOne,oneByOne,matchCost]
theorem exact_time_penalty (a b s t lam nu : ℚ) (ht : s < t) :
    twoByOne a b a s t s lam nu=|b-a|+nu*(t-s)+lam := by
  rw [onlyFinitePath,del,abs_of_nonneg (sub_nonneg.mpr ht.le)]
theorem stiffnessStrict (a b s t lam nu mu : ℚ) (ht:s < t) (h:nu < mu) :
    twoByOne a b a s t s lam nu < twoByOne a b a s t s lam mu := by
  rw [exact_time_penalty a b s t lam nu ht,exact_time_penalty a b s t lam mu ht]
  nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr ht)]
theorem actual_timestamp_contrast :
    twoByOne 2 5 2 1 2 1 1 2=6 ∧ twoByOne 2 5 2 1 4 1 1 2=10 :=
  by norm_num [twoByOne,oneByOne,matchCost,del]
def cell11 (a c s u nu : ℚ) : WithTop ℚ :=
    min (min ⊤ (↑(oneByOne a c s u nu))) ⊤
def cell21 (a b c s t u lam nu : ℚ) : WithTop ℚ :=
    min (min (cell11 a c s u nu + ↑(del a b s t lam nu)) ⊤) ⊤
theorem recurrence_with_infinite_boundaries (a b c s t u lam nu : ℚ) :
    cell21 a b c s t u lam nu=(↑(twoByOne a b c s t u lam nu):WithTop ℚ) := by
  simp [cell21,cell11,twoByOne,WithTop.coe_add]
#print axioms recurrence_with_infinite_boundaries
#print axioms onlyFinitePath
#print axioms exact_time_penalty
#print axioms stiffnessStrict
#print axioms actual_timestamp_contrast
end LeanMathProofs.Range1951_2000.N1998

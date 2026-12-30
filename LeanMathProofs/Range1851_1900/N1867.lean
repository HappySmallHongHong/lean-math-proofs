import Mathlib
/-! DML16 21–28 Theorem2.1. Exact directed path A-alpha matrix over rationals, determinant of xI−A equals x*(x−alpha)^n for path on n+1 vertices, source upper triangular mechanism. No spectral multiplicity theorem beyond determinant. -/
namespace LeanMathProofs.Range1851_1900.N1867
open Matrix
def apath (n : ℕ) (α x : ℚ) : Matrix (Fin (n+1)) (Fin (n+1)) ℚ :=
  fun i j => if i=j then (if i.val=n then x else x-α)
    else if j.val=i.val+1 then -(1-α) else 0
theorem triangular (n : ℕ) (α x : ℚ) : (apath n α x).BlockTriangular id := by
  intro i j h
  simp only [id_eq] at h
  have hne : i≠j := ne_of_gt h
  have hn : j.val≠i.val+1 := by omega
  simp [apath,hne,hn]
theorem characteristic (n : ℕ) (α x : ℚ) :
    (apath n α x).det = (x-α)^n*x := by
  rw [Matrix.det_of_upperTriangular (triangular n α x),Fin.prod_univ_castSucc]
  have hlast : (Fin.last n).val=n := rfl
  simp only [apath,if_pos rfl,hlast,Fin.coe_castSucc]
  simp [show ∀ i : Fin n, i.val≠n from fun i => by omega]
theorem witness : (apath 2 (1/2) 2).det = 9/2 := by rw [characteristic];norm_num
#print axioms LeanMathProofs.Range1851_1900.N1867.triangular
#print axioms LeanMathProofs.Range1851_1900.N1867.characteristic
#print axioms LeanMathProofs.Range1851_1900.N1867.witness
end LeanMathProofs.Range1851_1900.N1867

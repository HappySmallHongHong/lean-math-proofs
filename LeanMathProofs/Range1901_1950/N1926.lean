import Mathlib
/-! Andelic–da Fonseca DML14 (2024), Fig1–2 pp108–109. Exact balanced-tree 9-vertex adjacency/divisor intertwining and characteristic polynomial. -/
namespace LeanMathProofs.Range1901_1950.N1926
open Matrix
def part (i : Fin 9) : Fin 3 := if i=0 then 0 else if i.val≤2 then 1 else 2
def adjacent (i j : Fin 9) : Bool := decide ((i=0 ∧ (j=1 ∨ j=2)) ∨ (j=0 ∧ (i=1 ∨ i=2)) ∨ (i=1 ∧ 3 ≤ j.val ∧ j.val ≤ 5) ∨ (j=1 ∧ 3 ≤ i.val ∧ i.val ≤ 5) ∨ (i=2 ∧ 6 ≤ j.val) ∨ (j=2 ∧ 6 ≤ i.val))
def A : Matrix (Fin 9) (Fin 9) ℤ := fun i j=>if adjacent i j then 1 else 0
def E : Matrix (Fin 9) (Fin 3) ℤ := fun i j=>if part i=j then 1 else 0
def Q : Matrix (Fin 3) (Fin 3) ℤ := !![0,2,0;1,0,3;0,1,0]
theorem row_counts : A*E=E*Q := by decide
theorem polynomial (x : ℤ) : Matrix.det ((!![x,0,0;0,x,0;0,0,x] : Matrix (Fin 3) (Fin 3) ℤ)-Q)=x^3-5*x := by simp [Q,Matrix.det_fin_three,Matrix.sub_apply];ring
theorem leaf_difference : A.mulVec ![0,0,0,1,-1,0,0,0,0]=0 := by decide
#print axioms LeanMathProofs.Range1901_1950.N1926.row_counts
#print axioms LeanMathProofs.Range1901_1950.N1926.polynomial
#print axioms LeanMathProofs.Range1901_1950.N1926.leaf_difference
end LeanMathProofs.Range1901_1950.N1926

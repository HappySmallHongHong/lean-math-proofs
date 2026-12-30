import Mathlib
/-! DML15 (2025), Thm2.2 p10, local graph connectivity matrix. Actual K4 complete internally disjoint intermediate routes and P3 unique nonedge route; exact row-sum witnesses and source lower bound equality. -/
namespace LeanMathProofs.Range1901_1950.N1927
open Matrix
-- A direct route plus all single-intermediate routes in K4.
def internals (i j : Fin 4) : Finset (Fin 4) := (Finset.univ.erase i).erase j
theorem routes (i j : Fin 4) (h:i≠j) : (internals i j).card+1=3 := by
 fin_cases i <;> fin_cases j <;> simp_all [internals]
def K : Matrix (Fin 4) (Fin 4) ℚ := fun i j=>if i.val=j.val then 0 else 3
def P : Matrix (Fin 3) (Fin 3) ℚ := fun i j=>if i.val=j.val then 0 else 1
theorem K_eigen : K.mulVec (fun _=>1) = (fun _=>9) := by ext i; fin_cases i <;> norm_num [K,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
theorem P_eigen : P.mulVec (fun _=>1) = (fun _=>2) := by ext i; fin_cases i <;> norm_num [P,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
def bound (n d : ℚ) := (2*n-3)*d+(n-1)*(2-n)
theorem exact_bounds : bound 4 3=9 ∧ bound 3 (4/3)=2 := by norm_num [bound]
#print axioms LeanMathProofs.Range1901_1950.N1927.routes
#print axioms LeanMathProofs.Range1901_1950.N1927.K_eigen
#print axioms LeanMathProofs.Range1901_1950.N1927.P_eigen
#print axioms LeanMathProofs.Range1901_1950.N1927.exact_bounds
end LeanMathProofs.Range1901_1950.N1927

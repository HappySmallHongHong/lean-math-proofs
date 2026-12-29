import Mathlib.Tactic.IntervalCases
/-! Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2024/2024FermatContest.html
Q21. Row increment by 1 and column increment by 2 from a zero matrix.
Operations commute; final entry i,j is r_i+2*c_j with counts natural.
Determine total number of operations for the given nine final entries. -/
namespace LeanMathProofs.Range0451_0500.N0474
def matrix (r c : Fin 3 → ℕ) (i j : Fin 3) : ℕ := r i+2*c j
def increment (r : Fin 3 → ℕ) (k i : Fin 3) : ℕ := r i + if i=k then 1 else 0
theorem initial (i j : Fin 3) : matrix (fun _ => 0) (fun _ => 0) i j=0 := by
  simp [matrix]
theorem row_operation (r c : Fin 3 → ℕ) (k i j : Fin 3) :
    matrix (increment r k) c i j=matrix r c i j+(if i=k then 1 else 0) := by
  simp only [matrix,increment]
  omega
theorem column_operation (r c : Fin 3 → ℕ) (k i j : Fin 3) :
    matrix r (increment c k) i j=matrix r c i j+(if j=k then 2 else 0) := by
  simp only [matrix,increment]
  split_ifs <;> omega
def config (a b c x y z : ℕ) : Prop :=
  a+2*x=7 ∧ a+2*y=1 ∧ a+2*z=5 ∧
  b+2*x=9 ∧ b+2*y=3 ∧ b+2*z=7 ∧
  c+2*x=8 ∧ c+2*y=2 ∧ c+2*z=6
theorem counts_iff (a b c x y z : ℕ) :
    config a b c x y z ↔ a=1 ∧ b=3 ∧ c=2 ∧ x=3 ∧ y=0 ∧ z=2 := by
  unfold config
  omega
theorem total (a b c x y z : ℕ) (h : config a b c x y z) :
    a+b+c+x+y+z=11 := by
  have := (counts_iff a b c x y z).mp h
  omega
#print axioms initial
#print axioms row_operation
#print axioms column_operation
#print axioms counts_iff
#print axioms total
end LeanMathProofs.Range0451_0500.N0474

import Mathlib.Tactic
namespace LeanMathProofs.Range0551_0600.N0568
/-- Bank k has two height-two columns and four height-four columns. -/
def columnSum (k : ℕ) (j : Fin 6) : ℕ :=
  if j.val < 2 then 40*k + 4*j.val + 3
  else 80*k + 16*(j.val-2) + 26
def columnLabels (k : ℕ) (j : Fin 6) : List ℕ :=
  if j.val < 2 then [20*k+2*j.val+1, 20*k+2*j.val+2]
  else [20*k+4*(j.val-2)+5, 20*k+4*(j.val-2)+6,
        20*k+4*(j.val-2)+7, 20*k+4*(j.val-2)+8]
theorem columnSum_exact (k : ℕ) (j : Fin 6) :
  columnSum k j = (columnLabels k j).sum := by
  unfold columnSum columnLabels
  split <;> simp <;> omega
theorem solution : ∀ k j, columnSum k j ≠ 2013 := by
  intro k j
  fin_cases j <;> simp [columnSum] <;> omega
theorem no_column_labels_sum : ∀ k j, (columnLabels k j).sum ≠ 2013 := by
  intro k j
  rw [← columnSum_exact]
  exact solution k j
#print axioms solution
#print axioms no_column_labels_sum
end LeanMathProofs.Range0551_0600.N0568

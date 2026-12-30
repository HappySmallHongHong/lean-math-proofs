import Mathlib

/- JohnsonTwoJob — Della Croce & Schau arXiv2512.06119v4 Algorithm1 and makespan recurrence
Two-job two-machine deterministic flowshop; exact comparison of both orders via pairwise minimum and makespan gap; no n-job complexity asserted.
https://arxiv.org/pdf/2512.06119 -/
set_option autoImplicit false
noncomputable section
namespace LeanMathProofs.Range1801_1850.N1818
def ab (a b c d : ℝ) := a+max b c+d
def ba (a b c d : ℝ) := c+max d a+b
theorem comparison (a b c d : ℝ) : ab a b c d≤ba a b c d ↔ min a d≤ min c b := by
 unfold ab ba
 have h1 : max b c+min c b=b+c := by rw [min_comm c b,max_add_min]
 have h2 : max d a+min a d=a+d := by rw [min_comm a d,max_add_min,add_comm]
 constructor <;> intro h <;> linarith
theorem exact_gap (a b c d : ℝ) : ab a b c d-ba a b c d=min a d-min c b := by
 unfold ab ba
 have h1 : max b c+min c b=b+c := by rw [min_comm c b,max_add_min]
 have h2 : max d a+min a d=a+d := by rw [min_comm a d,max_add_min,add_comm]
 linarith
theorem strict_witness : ab 1 4 3 2 = 7 ∧ ba 1 4 3 2=9 := by norm_num [ab,ba,max_def]
#print axioms comparison
#print axioms exact_gap
#print axioms strict_witness
end LeanMathProofs.Range1801_1850.N1818

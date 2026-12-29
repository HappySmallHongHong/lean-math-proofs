import Mathlib

namespace LeanMathProofs.Range1601_1650.N1601

/-- Original labels of the six physical die faces, indexed separately. -/
def label (f : Fin 6) : ℕ := ![1,2,2,4,7,8] f
def changed (first second : Fin 6) : ℕ :=
  if label first % 2=1 then
    if label second%2=1 then 2*label second else label second
  else
    if label second%2=0 then label second/2 else label second

theorem outcome_count :
    (∑ a : Fin 6, ∑ b : Fin 6, if changed a b=2 then (1:ℕ) else 0)=10 := by decide

theorem probability :
    ((∑ a : Fin 6, ∑ b : Fin 6, if changed a b=2 then (1:ℕ) else 0 : ℕ):ℚ)/36=5/18 := by
  rw [outcome_count]
  norm_num

#print axioms outcome_count
#print axioms probability

end LeanMathProofs.Range1601_1650.N1601

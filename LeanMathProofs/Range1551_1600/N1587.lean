import Mathlib

namespace LeanMathProofs.Range1551_1600.N1587

/-- Exact four-position code. Digits 4,2,7 are counted physically, not as a set. -/
def valid (a b c d : Fin 10) : Bool :=
  let l := [a,b,c,d]
  decide (4 ∈ l ∧ b ≠ 4 ∧ d ≠ 4 ∧
    l.count 2 = 1 ∧ a ≠ 2 ∧ l.count 7 = 1 ∧
    (1 ∈ l ∨ 6 ∈ l ∨ l.count 4 = 2))

def tailCount (a b : Fin 10) :=
  ∑ c : Fin 10, ∑ d : Fin 10, if valid a b c d then (1:ℕ) else 0

def byFirst (a : Fin 10) := ∑ b : Fin 10, tailCount a b

theorem count_first (a : Fin 10) :
    byFirst a = (if a=4 then 14 else if a=7 then 4 else if a=1 ∨ a=6 then 2 else 0) := by
  fin_cases a <;> decide

theorem count_codes : (∑ a : Fin 10, byFirst a) = 22 := by
  simp_rw [count_first]
  decide

#print axioms count_first
#print axioms count_codes

end LeanMathProofs.Range1551_1600.N1587

import Mathlib

namespace LeanMathProofs.Range1551_1600.N1594

def valid (a b c : Fin 9) : Bool :=
  let x:=a.val+1
  let y:=b.val+1
  let z:=c.val+1
  decide (x<y ∧ y<z ∧ z=x+y)

theorem count : (∑ a : Fin 9, ∑ b : Fin 9, ∑ c : Fin 9,
    if valid a b c then (1:ℕ) else 0) = 16 := by decide

#print axioms count

end LeanMathProofs.Range1551_1600.N1594

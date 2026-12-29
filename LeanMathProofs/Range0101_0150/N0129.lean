import Lean
/- Source: https://www.emis.de/journals/HOA/IJMMS/27/12749.pdf
Q-algebra axiomatics (Neggers et al.); prove exchange consequences. -/
namespace LeanMathProofs.Range0101_0150.N0129
structure Q (α : Type) where
  op : α → α → α
  zero : α
  self : ∀ x, op x x = zero
  rightZero : ∀ x, op x zero = x
  exchange : ∀ x y z, op (op x y) z = op (op x z) y
theorem swapZero {α} (A : Q α) (x y : α) :
    A.op (A.op x y) x = A.op A.zero y := by
  rw [A.exchange, A.self]
theorem zeroImages {α} (A : Q α) (x y : α) (h : A.op x y = A.zero) :
    A.op A.zero x = A.op A.zero y := by
  rw [← swapZero A x y, h]
def witness : Q Int where
  op x y := x-y
  zero := 0
  self := by intro; omega
  rightZero := by intro; omega
  exchange := by intro; omega
#print axioms swapZero
#print axioms zeroImages
#print axioms witness
end LeanMathProofs.Range0101_0150.N0129

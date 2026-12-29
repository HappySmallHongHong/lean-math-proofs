import Lean
/- Source: https://encyclopediaofmath.org/wiki/BCH-algebra
BCH-algebra (Hu and Li) three axioms. Right-zero law derived rather than
assumed (unlike Q-algebra); establishing that right-translation by zero has trivial zero
kernel at the distinguished zero. -/
namespace LeanMathProofs.Range0051_0100.N0084
structure BCH (α : Type) where
  op : α → α → α
  zero : α
  self : ∀ x, op x x = zero
  antisymm : ∀ x y, op x y = zero → op y x = zero → x=y
  exchange : ∀ x y z, op (op x y) z = op (op x z) y
theorem zeroKernel {α} (A : BCH α) (x : α) (h : A.op x A.zero = A.zero) : x=A.zero := by
  apply A.antisymm x A.zero h
  have h' := A.exchange x x A.zero
  simpa only [A.self,h,Eq.comm] using h'
theorem rightZero {α} (A : BCH α) (x : α) : A.op x A.zero = x := by
  apply A.antisymm
  · have h := A.exchange x A.zero x
    simpa only [A.self] using h
  · apply zeroKernel A
    rw [A.exchange,A.self]
def witness : BCH Int where
  op x y := x-y
  zero := 0
  self := by intro; omega
  antisymm := by intro; omega
  exchange := by intro; omega
#print axioms zeroKernel
#print axioms rightZero
#print axioms witness
end LeanMathProofs.Range0051_0100.N0084

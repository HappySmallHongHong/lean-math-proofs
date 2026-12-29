import Lean
/- Source: https://pmc.ncbi.nlm.nih.gov/articles/PMC3839127/
Weak-BCC algebra, Definition 1. Derive a partial order and monotonicity. -/
namespace LeanMathProofs.Range0101_0150.N0141
structure W (α : Type) where
  op : α → α → α
  zero : α
  law : ∀ x y z, op (op (op x y) (op z y)) (op x z) = zero
  self : ∀ x, op x x = zero
  rightZero : ∀ x, op x zero = x
  antisymm : ∀ x y, op x y = zero → op y x = zero → x = y
def Le {α} (A : W α) (x y : α) := A.op x y = A.zero
theorem monoRight {α} (A : W α) (x z y : α) (h : Le A x z) :
    Le A (A.op x y) (A.op z y) := by
  unfold Le at *
  simpa only [h, A.rightZero] using A.law x y z
theorem trans {α} (A : W α) (x y z : α) (hxy : Le A x y) (hyz : Le A y z) :
    Le A x z := by
  have q := monoRight A x y z hxy
  unfold Le at *
  simpa only [hyz, A.rightZero] using q
def witness : W Int where
  op x y := x-y
  zero := 0
  law := by intro; omega
  self := by intro; omega
  rightZero := by intro; omega
  antisymm := by intro; omega
#print axioms monoRight
#print axioms trans
#print axioms witness
end LeanMathProofs.Range0101_0150.N0141

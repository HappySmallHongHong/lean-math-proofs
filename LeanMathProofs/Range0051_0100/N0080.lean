import Lean

/-!
# UP-algebras
Source: https://www.mdpi.com/2297-8747/23/4/69
The four UP axioms are hypotheses; derive an order together with left
monotonicity and antitonicity in the first argument. Witness: Boolean difference.
-/
namespace LeanMathProofs.Range0051_0100.N0080
structure UP (α : Type) where
  op : α → α → α
  zero : α
  distributive : ∀ x y z, op (op y z) (op (op x y) (op x z)) = zero
  zero_left : ∀ x, op zero x = x
  zero_right : ∀ x, op x zero = zero
  antisymm : ∀ x y, op x y = zero → op y x = zero → x = y

variable {α : Type} (A : UP α)
def le (x y : α) : Prop := A.op x y = A.zero

theorem reflexive (x : α) : le A x x := by
  unfold le
  simpa only [A.zero_left] using A.distributive A.zero A.zero x

theorem transitive (x y z : α) (hxy : le A x y)
    (hyz : le A y z) : le A x z := by
  unfold le at *
  simpa only [hxy, hyz, A.zero_left] using A.distributive x y z

theorem order_antisymm (x y : α) (hxy : le A x y)
    (hyx : le A y x) : x = y :=
  A.antisymm x y hxy hyx

theorem monotone (x y z : α) (h : le A x y) :
    le A (A.op z x) (A.op z y) := by
  unfold le at *
  simpa only [h, A.zero_left] using A.distributive z x y

theorem antitone (x y z : α) (h : le A x y) :
    le A (A.op y z) (A.op x z) := by
  unfold le at *
  simpa only [h, A.zero_left] using A.distributive x y z

def boolModel : UP Bool where
  op x y := y && !x
  zero := false
  distributive := by intro x y z; cases x <;> cases y <;> cases z <;> decide
  zero_left := by intro x; cases x <;> decide
  zero_right := by intro x; cases x <;> decide
  antisymm := by intro x y; cases x <;> cases y <;> decide

#print axioms reflexive
#print axioms transitive
#print axioms order_antisymm
#print axioms monotone
#print axioms antitone
#print axioms boolModel
end LeanMathProofs.Range0051_0100.N0080

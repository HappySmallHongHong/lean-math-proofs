import Lean
set_option autoImplicit false
/-!
# BE algebra
Source: https://www.jstage.jst.go.jp/article/isms/71/1/71_11/_pdf
The four defining identities are structural assumptions. Derive
x*(y*x)=1 and closure of the relation y≤z defined by y*z=1 under
left multiplication when z is fixed as an outer argument in the identity.
-/
namespace LeanMathProofs.Range0001_0050.N0024
structure BE (α : Type) where
  op : α → α → α
  one : α
  self_one : ∀ x, op x x = one
  right_one : ∀ x, op x one = one
  left_one : ∀ x, op one x = x
  exchange : ∀ x y z, op x (op y z) = op y (op x z)

theorem weakening {α : Type} (A : BE α) (x y : α) : A.op x (A.op y x) = A.one := by
  rw [A.exchange, A.self_one, A.right_one]

theorem triple_exchange {α : Type} (A : BE α) (w x y z : α) :
    A.op w (A.op x (A.op y z)) = A.op y (A.op x (A.op w z)) := by
  calc
    _ = A.op x (A.op w (A.op y z)) := A.exchange w x (A.op y z)
    _ = A.op x (A.op y (A.op w z)) := congrArg (A.op x) (A.exchange w y z)
    _ = _ := A.exchange x y (A.op w z)

def boolModel : BE Bool where
  op := fun x y => !x || y
  one := true
  self_one := by intro x; cases x <;> rfl
  right_one := by intro x; cases x <;> rfl
  left_one := by intro x; cases x <;> rfl
  exchange := by intro x y z; cases x <;> cases y <;> cases z <;> rfl

#print axioms weakening
#print axioms triple_exchange
#print axioms boolModel
end LeanMathProofs.Range0001_0050.N0024

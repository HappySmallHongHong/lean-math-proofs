import Lean
set_option autoImplicit false
/-!
# Abel–Grassmann groupoids with right identity
Source: https://link.springer.com/article/10.1007/s00233-013-9465-z
The left invertive law is assumed, not proven. A right identity forces a
commutative monoid. The model below is Boolean conjunction.
-/
namespace LeanMathProofs.Range0001_0050.N0021
structure RightUnital (α : Type) where
  mul : α → α → α
  unit : α
  invertive : ∀ a b c, mul (mul a b) c = mul (mul c b) a
  right_unit : ∀ a, mul a unit = a

theorem comm {α : Type} (G : RightUnital α) (a b : α) : G.mul a b = G.mul b a := by
  calc
    G.mul a b = G.mul (G.mul a G.unit) b := by rw [G.right_unit]
    _ = G.mul (G.mul b G.unit) a := G.invertive a G.unit b
    _ = G.mul b a := by rw [G.right_unit]

theorem left_unit {α : Type} (G : RightUnital α) (a : α) : G.mul G.unit a = a :=
  (comm G G.unit a).trans (G.right_unit a)

theorem assoc {α : Type} (G : RightUnital α) (a b c : α) :
    G.mul (G.mul a b) c = G.mul a (G.mul b c) := by
  rw [G.invertive a b c, comm G c b, comm G (G.mul b c) a]

def boolModel : RightUnital Bool where
  mul := (· && ·)
  unit := true
  invertive := by intro a b c; cases a <;> cases b <;> cases c <;> rfl
  right_unit := by intro a; cases a <;> rfl

#print axioms comm
#print axioms assoc
#print axioms left_unit
#print axioms boolModel
end LeanMathProofs.Range0001_0050.N0021

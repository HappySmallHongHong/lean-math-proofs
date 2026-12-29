import Lean

/-! Inclines of algebraic structures (Cao, Kim and Roush),
https://www.sciencedirect.com/science/article/abs/pii/016501149400350G .
The additive order is preserved by products and multiplication is contracting.
-/
namespace LeanMathProofs.Range0251_0300.N0300
structure Incline (A : Type) where
  add : A → A → A
  mul : A → A → A
  addAssoc : ∀ x y z, add (add x y) z = add x (add y z)
  addComm : ∀ x y, add x y = add y x
  addIdem : ∀ x, add x x = x
  mulAssoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  leftDistrib : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  rightDistrib : ∀ x y z, mul (add x y) z = add (mul x z) (mul y z)
  contractL : ∀ x y, add (mul x y) x = x
  contractR : ∀ x y, add (mul x y) y = y

variable {A : Type} (I : Incline A)
def le (x y : A) := I.add x y = y

theorem trans {x y z : A} (hxy : le I x y) (hyz : le I y z) : le I x z := by
  unfold le at *
  calc
    I.add x z = I.add x (I.add y z) := congrArg (I.add x) hyz.symm
    _ = I.add (I.add x y) z := (I.addAssoc x y z).symm
    _ = z := by rw [hxy, hyz]

theorem mulMonotone {x y : A} (h : le I x y) (z : A) :
    le I (I.mul x z) (I.mul y z) ∧ le I (I.mul z x) (I.mul z y) := by
  unfold le at *
  constructor
  · rw [← I.rightDistrib, h]
  · rw [← I.leftDistrib, h]

theorem threeFactors (x y z : A) :
    le I (I.mul (I.mul x y) z) x ∧ le I (I.mul (I.mul x y) z) y ∧
    le I (I.mul (I.mul x y) z) z := by
  exact ⟨trans I (I.contractL _ _) (I.contractL _ _),
    trans I (I.contractL _ _) (I.contractR _ _), I.contractR _ _⟩

def model : Incline Bool where
  add := Bool.or
  mul := Bool.and
  addAssoc := by decide
  addComm := by decide
  addIdem := by decide
  mulAssoc := by decide
  leftDistrib := by decide
  rightDistrib := by decide
  contractL := by decide
  contractR := by decide

#print axioms trans
#print axioms mulMonotone
#print axioms threeFactors
#print axioms model
end LeanMathProofs.Range0251_0300.N0300

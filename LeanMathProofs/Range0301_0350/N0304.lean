import Lean

/-! Right near semirings (Chajda and Länger),
https://arxiv.org/abs/1809.09537 .
Nonassociative multiplication is allowed. For additive-idempotent near
semirings, right multiplication preserves the additive order.
-/
namespace LeanMathProofs.Range0301_0350.N0304
structure RightNearSemiring (A : Type) where
  zero : A
  one : A
  add : A → A → A
  mul : A → A → A
  addAssoc : ∀ x y z, add (add x y) z = add x (add y z)
  addComm : ∀ x y, add x y = add y x
  addZero : ∀ x, add x zero = x
  mulOne : ∀ x, mul x one = x
  oneMul : ∀ x, mul one x = x
  zeroMul : ∀ x, mul zero x = zero
  mulZero : ∀ x, mul x zero = zero
  distrib : ∀ x y z, mul (add x y) z = add (mul x z) (mul y z)

variable {A : Type} (R : RightNearSemiring A)
def le (x y : A) := R.add x y = y

theorem rightMonotone (x y z : A) (h : le R x y) : le R (R.mul x z) (R.mul y z) := by
  unfold le at *
  rw [← R.distrib, h]

theorem monotonicityComposite (x y z w : A) (h : le R x y) :
    le R (R.mul (R.mul x z) w) (R.mul (R.mul y z) w) :=
  rightMonotone R _ _ _ (rightMonotone R _ _ _ h)

def model : RightNearSemiring Bool where
  zero := false
  one := true
  add := Bool.or
  mul := Bool.and
  addAssoc := by decide
  addComm := by decide
  addZero := by decide
  mulOne := by decide
  oneMul := by decide
  zeroMul := by decide
  mulZero := by decide
  distrib := by decide

def mul4 (x y : Fin 4) : Fin 4 :=
  if x = 0 ∨ y = 0 then 0
  else if x = 3 then y
  else if y = 3 then x
  else if y = 1 then 1
  else if x = 1 then 0 else 1

def nonSemiringModel : RightNearSemiring (Fin 4) where
  zero := 0
  one := 3
  add := fun x y => if x.val ≤ y.val then y else x
  mul := mul4
  addAssoc := by decide
  addComm := by decide
  addZero := by decide
  mulOne := by decide
  oneMul := by decide
  zeroMul := by decide
  mulZero := by decide
  distrib := by decide

theorem leftDistribFails : nonSemiringModel.mul 1 (nonSemiringModel.add 1 2) ≠
    nonSemiringModel.add (nonSemiringModel.mul 1 1) (nonSemiringModel.mul 1 2) := by decide

#print axioms nonSemiringModel
#print axioms leftDistribFails
#print axioms rightMonotone
#print axioms monotonicityComposite
#print axioms model
end LeanMathProofs.Range0301_0350.N0304

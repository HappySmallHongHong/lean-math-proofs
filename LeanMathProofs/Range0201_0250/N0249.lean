import Lean
/- Source: https://link.springer.com/content/pdf/10.1007/s00500-017-2983-y.pdf#page=1
Chajda–Länger GBR identities (1)–(8). Derive involution law of 1+x,
1+1=0, and induced absorption law without assuming associative addition.
-/
namespace LeanMathProofs.Range0201_0250.N0249
structure QB (α : Type) where
  add : α → α → α
  mul : α → α → α
  z : α
  u : α
  aComm : ∀ x y, add x y=add y x
  aZero : ∀ x, add x z=x
  mAssoc : ∀ x y w, mul (mul x y) w=mul x (mul y w)
  mComm : ∀ x y, mul x y=mul y x
  mIdem : ∀ x, mul x x=x
  mZero : ∀ x, mul x z=z
  mUnit : ∀ x, mul x u=x
  law : ∀ x y, add u (mul (add u (mul x y)) (add u y))=y
def inv {α} (R : QB α) (x : α) := R.add R.u x
theorem invol {α} (R : QB α) (x : α) : inv R (inv R x)=x := by
  unfold inv
  simpa only [R.mIdem] using R.law x x
theorem onePlusOne {α} (R : QB α) : R.add R.u R.u=R.z := by
  simpa only [inv,R.aZero] using invol R R.z
theorem absorption {α} (R : QB α) (x y : α) :
    R.mul (inv R (R.mul x y)) (inv R y)=inv R y := by
  have h := congrArg (inv R) (R.law x y)
  change inv R (inv R (R.mul (inv R (R.mul x y)) (inv R y))) = inv R y at h
  simpa only [invol R] using h
def witness : QB Bool where
  add := Bool.xor
  mul := Bool.and
  z := false
  u := true
  aComm := by decide
  aZero := by decide
  mAssoc := by decide
  mComm := by decide
  mIdem := by decide
  mZero := by decide
  mUnit := by decide
  law := by decide
#print axioms invol
#print axioms onePlusOne
#print axioms absorption
#print axioms witness
end LeanMathProofs.Range0201_0250.N0249

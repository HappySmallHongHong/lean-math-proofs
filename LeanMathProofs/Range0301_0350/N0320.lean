import Lean
/-! Sankappanavar, Semi-De Morgan algebras (1987),
https://doi.org/10.2307/2274359 . Bounded distributive lattice with five
negation equations. The double-negation image is idempotent and closed
under meets, even when negation itself is not involutive.
-/
namespace LeanMathProofs.Range0301_0350.N0320
structure SDM (A : Type) where
  zero : A
  one : A
  meet : A → A → A
  join : A → A → A
  meetIdem : ∀ x, meet x x = x
  joinIdem : ∀ x, join x x = x
  meetAssoc : ∀ x y z, meet (meet x y) z = meet x (meet y z)
  joinAssoc : ∀ x y z, join (join x y) z = join x (join y z)
  meetComm : ∀ x y, meet x y = meet y x
  joinComm : ∀ x y, join x y = join y x
  absorbM : ∀ x y, meet x (join x y) = x
  absorbJ : ∀ x y, join x (meet x y) = x
  distrib : ∀ x y z, meet x (join y z) = join (meet x y) (meet x z)
  zeroJoin : ∀ x, join zero x = x
  oneMeet : ∀ x, meet one x = x
  neg : A → A
  bottom : neg zero = one
  top : neg one = zero
  demorgan : ∀ x y, neg (join x y) = meet (neg x) (neg y)
  doubleMeet : ∀ x y, neg (neg (meet x y)) = meet (neg (neg x)) (neg (neg y))
  triple : ∀ x, neg (neg (neg x)) = neg x

variable {A : Type} (D : SDM A)
theorem antitoneNeg {x y : A} (h : D.join x y = y) :
    D.meet (D.neg y) (D.neg x) = D.neg y := by
  have e := D.demorgan x y
  rw [h, D.meetComm] at e
  exact e.symm

theorem doubleIdem (x : A) : D.neg (D.neg (D.neg (D.neg x))) = D.neg (D.neg x) :=
  D.triple (D.neg x)

theorem fixedMeet (x y : A) (hx : D.neg (D.neg x) = x)
    (hy : D.neg (D.neg y) = y) : D.neg (D.neg (D.meet x y)) = D.meet x y := by
  rw [D.doubleMeet, hx, hy]

def model : SDM (Fin 3) where
  zero := 0
  one := 2
  meet := fun x y => if x.val ≤ y.val then x else y
  join := fun x y => if x.val ≤ y.val then y else x
  meetIdem := by decide
  joinIdem := by decide
  meetAssoc := by decide
  joinAssoc := by decide
  meetComm := by decide
  joinComm := by decide
  absorbM := by decide
  absorbJ := by decide
  distrib := by decide
  zeroJoin := by decide
  oneMeet := by decide
  neg := fun x => if x = 0 then 2 else 0
  bottom := by decide
  top := by decide
  demorgan := by decide
  doubleMeet := by decide
  triple := by decide

theorem notInvolutive : model.neg (model.neg 1) ≠ 1 := by decide

#print axioms antitoneNeg
#print axioms doubleIdem
#print axioms fixedMeet
#print axioms model
#print axioms notInvolutive
end LeanMathProofs.Range0301_0350.N0320

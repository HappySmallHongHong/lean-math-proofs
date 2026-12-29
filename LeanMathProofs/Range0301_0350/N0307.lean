import Lean
/-! Pseudo BL-algebras and DR-l-monoids, Section 1,
https://emis.de/ft/45505 . A bounded lattice monoid with two residuals,
divisibility and prelinearity. The Heyting chain witness need not be
a pseudo-MV algebra (double negation fails).
-/
namespace LeanMathProofs.Range0301_0350.N0307
structure PBL (A : Type) where
  le : A → A → Prop
  refl : ∀ x, le x x
  trans : ∀ x y z, le x y → le y z → le x z
  antisymm : ∀ x y, le x y → le y x → x=y
  zero : A
  one : A
  bottom : ∀ x, le zero x
  top : ∀ x, le x one
  meet : A → A → A
  join : A → A → A
  meetL : ∀ x y, le (meet x y) x
  meetR : ∀ x y, le (meet x y) y
  greatest : ∀ x y z, le z x → le z y → le z (meet x y)
  joinL : ∀ x y, le x (join x y)
  joinR : ∀ x y, le y (join x y)
  least : ∀ x y z, le x z → le y z → le (join x y) z
  mul : A → A → A
  assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  oneMul : ∀ x, mul one x = x
  mulOne : ∀ x, mul x one = x
  arr : A → A → A
  rarr : A → A → A
  residL : ∀ x y z, le (mul x y) z ↔ le x (arr y z)
  residR : ∀ x y z, le (mul x y) z ↔ le y (rarr x z)
  divL : ∀ x y, meet x y = mul (arr x y) x
  divR : ∀ x y, meet x y = mul x (rarr x y)
  prelinearL : ∀ x y, join (arr x y) (arr y x) = one
  prelinearR : ∀ x y, join (rarr x y) (rarr y x) = one

variable {A : Type} (B : PBL A)
theorem arrTopIff (x y : A) : B.arr x y = B.one ↔ B.le x y := by
  constructor
  · intro h
    have he := (B.residL B.one x y).mpr (by rw [h]; exact B.refl _)
    rw [B.oneMul] at he
    exact he
  · intro h
    apply B.antisymm
    · exact B.top _
    · apply (B.residL B.one x y).mp
      rw [B.oneMul]
      exact h

theorem rarrTopIff (x y : A) : B.rarr x y = B.one ↔ B.le x y := by
  constructor
  · intro h
    have he := (B.residR x B.one y).mpr (by rw [h]; exact B.refl _)
    rw [B.mulOne] at he
    exact he
  · intro h
    apply B.antisymm
    · exact B.top _
    · apply (B.residR x B.one y).mp
      rw [B.mulOne]
      exact h

theorem contract (x y : A) : B.le (B.mul x y) (B.meet x y) := by
  apply B.greatest
  · apply (B.residR x y x).mpr
    rw [(rarrTopIff B x x).mpr (B.refl x)]
    exact B.top y
  · apply (B.residL x y y).mpr
    rw [(arrTopIff B y y).mpr (B.refl y)]
    exact B.top x

abbrev fLe (x y : Fin 3) := x.val ≤ y.val
def fMin (x y : Fin 3) := if x.val ≤ y.val then x else y
def fMax (x y : Fin 3) := if x.val ≤ y.val then y else x
def fImp (x y : Fin 3) : Fin 3 := if x.val ≤ y.val then 2 else y

def model : PBL (Fin 3) where
  le := fLe
  refl := by decide
  trans := by decide
  antisymm := by decide
  zero := 0
  one := 2
  bottom := by decide
  top := by decide
  meet := fMin
  join := fMax
  meetL := by decide
  meetR := by decide
  greatest := by decide
  joinL := by decide
  joinR := by decide
  least := by decide
  mul := fMin
  assoc := by decide
  oneMul := by decide
  mulOne := by decide
  arr := fImp
  rarr := fImp
  residL := by decide
  residR := by decide
  divL := by decide
  divR := by decide
  prelinearL := by decide
  prelinearR := by decide

theorem doubleNegFails : model.arr (model.rarr 1 model.zero) model.zero ≠ 1 := by decide

#print axioms arrTopIff
#print axioms rarrTopIff
#print axioms contract
#print axioms model
#print axioms doubleNegFails
end LeanMathProofs.Range0301_0350.N0307

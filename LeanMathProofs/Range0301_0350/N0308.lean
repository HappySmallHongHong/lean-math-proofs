import Lean
/-! Quantum B-algebras, four axioms in Definition 1 of
https://www.mdpi.com/2073-8994/13/8/1381 .
Unitality is an additional predicate, and a unit is unique.
-/
namespace LeanMathProofs.Range0301_0350.N0308

structure QB (A : Type) where
  le : A → A → Prop
  refl : ∀ x, le x x
  trans : ∀ x y z, le x y → le y z → le x z
  antisymm : ∀ x y, le x y → le y x → x = y
  arr : A → A → A
  rarr : A → A → A
  law1 : ∀ x y z, le (arr y z) (arr (arr x y) (arr x z))
  law2 : ∀ x y z, le (rarr y z) (rarr (rarr x y) (rarr x z))
  mono : ∀ x y z, le y z → le (arr x y) (arr x z)
  residuation : ∀ x y z, le x (arr y z) ↔ le y (rarr x z)

variable {A : Type} (Q : QB A)
def IsUnit (u : A) := ∀ x, Q.arr u x = x ∧ Q.rarr u x = x

theorem unitUnique (u v : A) (hu : IsUnit Q u) (hv : IsUnit Q v) : u = v := by
  apply Q.antisymm
  · have h : Q.le v (Q.arr u v) := by rw [(hu v).1]; exact Q.refl v
    have h' := (Q.residuation v u v).mp h
    rw [(hv v).2] at h'
    exact h'
  · have h : Q.le u (Q.arr v u) := by rw [(hv u).1]; exact Q.refl u
    have h' := (Q.residuation u v u).mp h
    rw [(hu u).2] at h'
    exact h'

theorem antitoneArr (x y z : A) (h : Q.le x y) : Q.le (Q.arr y z) (Q.arr x z) := by
  have h1 := (Q.residuation (Q.arr y z) y z).mp (Q.refl _)
  exact (Q.residuation (Q.arr y z) x z).mpr (Q.trans _ _ _ h h1)

abbrev bLe (a b : Bool) : Prop := a = false ∨ b = true
def bImp (a b : Bool) : Bool := !a || b

def model : QB Bool where
  le := bLe
  refl := by decide
  trans := by decide
  antisymm := by decide
  arr := bImp
  rarr := bImp
  law1 := by decide
  law2 := by decide
  mono := by decide
  residuation := by decide

theorem modelUnit : IsUnit model true := by
  intro x
  cases x <;> decide

#print axioms unitUnique
#print axioms antitoneArr
#print axioms model
#print axioms modelUnit
end LeanMathProofs.Range0301_0350.N0308

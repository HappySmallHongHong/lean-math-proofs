import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Prod
/-! Priess-Crampe and Ribenboim generalized ultrametric spaces in
https://www.irishmathsoc.org/bull41/bull41/sedanew.pdf#page=2 .
Values may lie in any partially ordered set with bottom, not necessarily
a chain. Equal-radius balls are equal when they intersect.
-/
namespace LeanMathProofs.Range0351_0400.N0366
structure GUM (X D : Type) where
  nonempty : Nonempty X
  le : D → D → Prop
  bottom : D
  refl : ∀ x, le x x
  trans : ∀ x y z, le x y → le y z → le x z
  antisymm : ∀ x y, le x y → le y x → x=y
  bot : ∀ x, le bottom x
  d : X → X → D
  sep : ∀ x y, d x y=bottom ↔ x=y
  symm : ∀ x y, d x y=d y x
  strongTri : ∀ x y z r, le (d x y) r → le (d y z) r → le (d x z) r

variable {X D : Type} (G : GUM X D)
def ball (x : X) (r : D) := fun y => G.le (G.d x y) r

theorem ballsCoincide (x y z : X) (r : D) (h1 : ball G x r z) (h2 : ball G y r z) :
    ∀ w, ball G x r w ↔ ball G y r w := by
  have h2' : G.le (G.d z y) r := by rw [G.symm]; exact h2
  have hxy := G.strongTri x z y r h1 h2'
  have hyx : G.le (G.d y x) r := by rw [G.symm]; exact hxy
  intro w
  exact ⟨G.strongTri y x w r hyx,G.strongTri x y w r hxy⟩

abbrev bLe (x y : Bool) := x=false ∨ y=true
abbrev pLe (a b : Bool × Bool) := bLe a.1 b.1 ∧ bLe a.2 b.2
def model : GUM (Bool × Bool) (Bool × Bool) where
  nonempty := ⟨(false,false)⟩
  le := pLe
  bottom := (false,false)
  refl := by decide
  trans := by decide
  antisymm := by decide
  bot := by decide
  d := fun x y => (Bool.xor x.1 y.1, Bool.xor x.2 y.2)
  sep := by decide
  symm := by decide
  strongTri := by decide

theorem incomparableValues :
   ¬ model.le (model.d (false,false) (true,false)) (model.d (false,false) (false,true)) ∧
   ¬ model.le (model.d (false,false) (false,true)) (model.d (false,false) (true,false)) := by
  change ¬ pLe (true,false) (false,true) ∧ ¬ pLe (false,true) (true,false)
  decide

#print axioms ballsCoincide
#print axioms model
#print axioms incomparableValues
end LeanMathProofs.Range0351_0400.N0366

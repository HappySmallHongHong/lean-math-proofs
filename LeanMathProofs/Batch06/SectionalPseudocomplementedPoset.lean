import Lean
/-! Chajda et al., Filters and congruences in sectionally pseudocomplemented
lattices and posets, Definition 3.1,
https://doi.org/10.1007/s00500-021-05900-4 .
The cone axiom characterizes the implication order.
-/
namespace Batch06.SectionalPseudocomplementedPoset
abbrev Cond {A : Type} (le : A → A → Prop) (a b c : A) :=
  ∀ x, ((∀ u, le a u → le b u → le x u) ∧ le x c) ↔ le x b

structure SPPoset (A : Type) where
  le : A → A → Prop
  refl : ∀ x, le x x
  trans : ∀ x y z, le x y → le y z → le x z
  antisymm : ∀ x y, le x y → le y x → x = y
  top : A
  topness : ∀ x, le x top
  op : A → A → A
  valid : ∀ a b, Cond le a b (op a b)
  greatest : ∀ a b c, Cond le a b c → le c (op a b)

variable {A : Type} (P : SPPoset A)
theorem rightBound (a b : A) : P.le b (P.op a b) :=
  ((P.valid a b b).mpr (P.refl b)).2

theorem topIff (a b : A) : P.op a b = P.top ↔ P.le a b := by
  constructor
  · intro h
    apply (P.valid a b a).mp
    exact ⟨fun u hu _ => hu, by rw [h]; exact P.topness a⟩
  · intro h
    apply P.antisymm
    · exact P.topness _
    · apply P.greatest
      intro x
      constructor
      · intro hx
        exact hx.1 b h (P.refl b)
      · intro hx
        exact ⟨fun u _ hbu => P.trans _ _ _ hx hbu, P.topness x⟩

theorem topLeft (a : A) : P.op P.top a = a := by
  apply P.antisymm
  · apply (P.valid P.top a (P.op P.top a)).mp
    exact ⟨fun u hu _ => P.trans _ _ _ (P.topness _) hu, P.refl _⟩
  · exact rightBound P _ _

abbrev bLe (x y : Bool) := x = false ∨ y = true
def model : SPPoset Bool where
  le := bLe
  refl := by decide
  trans := by decide
  antisymm := by decide
  top := true
  topness := by decide
  op := fun x y => !x || y
  valid := by decide
  greatest := by decide

#print axioms rightBound
#print axioms topIff
#print axioms topLeft
#print axioms model
end Batch06.SectionalPseudocomplementedPoset

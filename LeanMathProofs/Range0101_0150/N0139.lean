import Lean
/- Source: https://bibliotekanauki.pl/articles/725454.pdf
Relational axioms of a trellis/weakly associative lattice:
reflexive antisymmetric relation and binary lower/upper bounds with universal properties.
A 3-cycle witnesses that transitivity is independent. -/
namespace LeanMathProofs.Range0101_0150.N0139
structure Trellis (α : Type) where
  le : α → α → Prop
  refl : ∀ x, le x x
  antisymm : ∀ x y, le x y → le y x → x = y
  meet : α → α → α
  join : α → α → α
  meetLower : ∀ x y, le (meet x y) x ∧ le (meet x y) y
  meetGreatest : ∀ x y z, le z x → le z y → le z (meet x y)
  joinUpper : ∀ x y, le x (join x y) ∧ le y (join x y)
  joinLeast : ∀ x y z, le x z → le y z → le (join x y) z
theorem meetRel {α} (T : Trellis α) (x y : α) : T.meet x y = x ↔ T.le x y := by
  constructor
  · intro h
    have h' := (T.meetLower x y).2
    simpa only [h] using h'
  · intro h
    exact T.antisymm _ _ (T.meetLower x y).1 (T.meetGreatest x y x (T.refl x) h)
abbrev cycleR (a b : Fin 3) : Prop := a = b ∨ a+1 = b
def cycleModel : Trellis (Fin 3) where
  le := cycleR
  refl := by decide
  antisymm := by decide
  meet x y := if cycleR x y then x else y
  join x y := if cycleR x y then y else x
  meetLower := by decide
  meetGreatest := by decide
  joinUpper := by decide
  joinLeast := by decide
theorem nonTransitive : ∃ x y z : Fin 3, cycleModel.le x y ∧ cycleModel.le y z ∧ ¬ cycleModel.le x z :=
  ⟨0,1,2,by change cycleR 0 1; decide,by change cycleR 1 2; decide,by change ¬ cycleR 0 2; decide⟩
#print axioms meetRel
#print axioms cycleModel
#print axioms nonTransitive
end LeanMathProofs.Range0101_0150.N0139

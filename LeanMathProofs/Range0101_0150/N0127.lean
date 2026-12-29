import Lean
/- Source: https://files01.core.ac.uk/download/219380551.pdf#page=13
Roller's poc-set axioms. Derive the greatest element from the least element
and show a chosen side set is upward closed if pairwise coherent.
-/
namespace LeanMathProofs.Range0101_0150.N0127
structure Poc (α : Type) where
  le : α → α → Prop
  zero : α
  star : α → α
  refl : ∀ x, le x x
  trans : ∀ x y z, le x y → le y z → le x z
  antisymm : ∀ x y, le x y → le y x → x = y
  least : ∀ x, le zero x
  invol : ∀ x, star (star x) = x
  reverse : ∀ x y, le x y → le (star y) (star x)
  proper : ∀ x, le x (star x) → x = zero
theorem greatest {α} (P : Poc α) (x : α) : P.le x (P.star P.zero) := by
  simpa only [P.invol] using P.reverse P.zero (P.star x) (P.least (P.star x))
theorem chosenUpward {α} (P : Poc α) (U : α → Prop)
    (choose : ∀ x, U x ∨ U (P.star x))
    (coherent : ∀ x y, U x → U y → ¬ P.le x (P.star y))
    (x y : α) (hx : U x) (hxy : P.le x y) : U y := by
  exact (choose y).elim id (fun hy => False.elim (coherent x (P.star y) hx hy (by simpa only [P.invol] using hxy)))
def witness : Poc Bool where
  le x y := x = false ∨ y = true
  zero := false
  star := Bool.not
  refl := by decide
  trans := by decide
  antisymm := by decide
  least := by decide
  invol := by decide
  reverse := by decide
  proper := by decide
#print axioms greatest
#print axioms chosenUpward
#print axioms witness
end LeanMathProofs.Range0101_0150.N0127

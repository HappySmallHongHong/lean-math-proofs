import Lean
/- Source: https://www.jams.jp/scm/contents/Vol-2-3/2-3-11.pdf
BH-algebra axioms. Their zero-defined relation need not be transitive.
Concrete four-element independence witness. -/
namespace LeanMathProofs.Range0051_0100.N0085
structure BH (α : Type) where
  op : α → α → α
  zero : α
  self : ∀ x, op x x = zero
  rightZero : ∀ x, op x zero = x
  antisymm : ∀ x y, op x y = zero → op y x = zero → x = y
def diff (x y : Fin 4) : Fin 4 :=
  if x = y ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 3) then 0 else x
def witness : BH (Fin 4) where
  op := diff
  zero := 0
  self := by decide
  rightZero := by decide
  antisymm := by decide
theorem relationNotTransitive :
    ∃ x y z : Fin 4, witness.op x y = 0 ∧ witness.op y z = 0 ∧ witness.op x z ≠ 0 :=
  ⟨1,2,3,by decide,by decide,by decide⟩
#print axioms witness
#print axioms relationNotTransitive
end LeanMathProofs.Range0051_0100.N0085

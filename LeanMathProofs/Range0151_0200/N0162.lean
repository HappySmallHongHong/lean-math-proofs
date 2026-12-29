import Lean
/- Source: https://www.matematica.uns.edu.ar/xivcm/comunicaciones/logica/Monteiro-2017-Gonzalez.pdf#page=3
Distributive nearlattice, three ternary identities. Each join-section is idempotent,
derived from the ternary identities rather than assumed. -/
namespace LeanMathProofs.Range0151_0200.N0162
structure DN (α : Type) where
  m : α → α → α → α
  first : ∀ x y, m x y x = x
  second : ∀ x y z u w, m (m x y z) (m y (m u x z) z) w = m w w (m y (m x u z) z)
  third : ∀ x y z w, m x x (m y z w) = m (m x x y) (m x x z) w
def join {α} (A : DN α) (x y : α) := A.m x x y
theorem sectionIdem {α} (A : DN α) (x y : α) :
    join A x (join A x y) = join A x y := by
  unfold join
  simpa only [A.first] using A.third x x x y
def witness : DN Bool where
  m x y z := (x || z) && (y || z)
  first := by decide
  second := by decide
  third := by decide
#print axioms sectionIdem
#print axioms witness
end LeanMathProofs.Range0151_0200.N0162

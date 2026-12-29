import Lean
/- Source: https://www.sciencedirect.com/science/article/pii/S0022247X2100809X
Orthogonality space (symmetric irreflexive). Derive triple-complement equality,
and show any subset cannot meet its own perpendicular.
-/
namespace LeanMathProofs.Range0151_0200.N0187
structure OS (α : Type) where
  ortho : α → α → Prop
  symm : ∀ x y, ortho x y → ortho y x
  irref : ∀ x, ¬ ortho x x
def perp {α} (S : OS α) (A : α → Prop) (x : α) := ∀ y, A y → S.ortho x y
theorem extensive {α} (S : OS α) (A : α → Prop) (x : α) (hx : A x) :
    perp S (perp S A) x := by
  intro y hy
  exact S.symm y x (hy x hx)
theorem triplePerp {α} (S : OS α) (A : α → Prop) :
    perp S (perp S (perp S A)) = perp S A := by
  funext x; apply propext
  refine ⟨?_, extensive S (perp S A) x⟩
  intro h y hy
  exact h y (extensive S A y hy)
theorem disjoint {α} (S : OS α) (A : α → Prop) (x : α) :
    ¬ (A x ∧ perp S A x) := fun h => S.irref x (h.2 x h.1)
def witness : OS Bool where
  ortho x y := x ≠ y
  symm := by decide
  irref := by decide
#print axioms extensive
#print axioms triplePerp
#print axioms disjoint
#print axioms witness
end LeanMathProofs.Range0151_0200.N0187

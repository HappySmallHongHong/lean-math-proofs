import Lean
/- Source: https://www.math.md/files/qrs/y23-n2/v23-n2-%28pp319-324%29.pdf
Ternary semigroup associativity; every middle-element binary retract is associative. -/
namespace LeanMathProofs.Range0101_0150.N0137
structure TS (α : Type) where
  op : α → α → α → α
  assoc₁ : ∀ a b c d e, op (op a b c) d e = op a (op b c d) e
  assoc₂ : ∀ a b c d e, op a (op b c d) e = op a b (op c d e)
def retract {α} (S : TS α) (m x y : α) := S.op x m y
theorem retractAssoc {α} (S : TS α) (m a b c : α) :
    retract S m (retract S m a b) c = retract S m a (retract S m b c) := by
  unfold retract
  exact (S.assoc₁ a m b m c).trans (S.assoc₂ a m b m c)
def boolWitness : TS Bool where
  op a b c := a && b && c
  assoc₁ := by decide
  assoc₂ := by decide
#print axioms retractAssoc
#print axioms boolWitness
end LeanMathProofs.Range0101_0150.N0137

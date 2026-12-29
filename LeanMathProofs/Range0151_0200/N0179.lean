import Lean
/- Source: https://www.numdam.org/item/SD_1966-1967__20_2_A8_0.pdf#page=2
Abbott implication algebra: contraction, quasi-commutativity, and exchange.
The derived join-like operation absorbs a repeated operand.
-/
namespace LeanMathProofs.Range0151_0200.N0179
structure IA (α : Type) where
  op : α → α → α
  contract : ∀ a b, op (op a b) a = a
  quasi : ∀ a b, op (op a b) b = op (op b a) a
  exchange : ∀ a b c, op a (op b c) = op b (op a c)
theorem implicationIdem {α} (A : IA α) (a b : α) : A.op a (A.op a b) = A.op a b := by
  calc
    A.op a (A.op a b) = A.op (A.op (A.op a b) a) (A.op a b) := congrArg (fun t => A.op t (A.op a b)) (A.contract a b).symm
    _ = A.op a b := A.contract (A.op a b) a
theorem joinAbsorb {α} (A : IA α) (a b : α) :
    A.op (A.op (A.op a b) b) (A.op a b) = A.op a b := A.contract (A.op a b) b
def witness : IA Bool where
  op x y := !x || y
  contract := by decide
  quasi := by decide
  exchange := by decide
#print axioms implicationIdem
#print axioms joinAbsorb
#print axioms witness
end LeanMathProofs.Range0151_0200.N0179

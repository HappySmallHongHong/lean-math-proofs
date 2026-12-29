import Mathlib.Tactic
/-! Andy Liu, Heaven and Earth, Mathematics Competitions 25(2) (2012), Earthly P9.
True means Knight. A claim of exactly one knave among two neighbors is XOR. -/
namespace LeanMathProofs.Range0951_1000.N0955
def Fits (a b c d e f g : Bool) : Prop :=
  a=(g != b) ∧ b=(a != c) ∧ c=(b != d) ∧ d=(c != e) ∧
  e=(d != f) ∧ f=(e != g) ∧ g=(f != a)
theorem classification : ∀ a b c d e f g : Bool,
    Fits a b c d e f g ↔ a=false ∧ b=false ∧ c=false ∧ d=false ∧ e=false ∧ f=false ∧ g=false := by
  unfold Fits
  intro a b c d e f g
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cases g <;> decide
#print axioms classification
end LeanMathProofs.Range0951_1000.N0955

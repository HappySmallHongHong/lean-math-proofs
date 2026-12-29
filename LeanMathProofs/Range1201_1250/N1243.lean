import Mathlib.Tactic
namespace LeanMathProofs.Range1201_1250.N1243
/-! CMS COMC 2002 B2(a). Digits A,B in 0..9; product of decimal numbers
2A5 and 13B is divisible by 36. Classify all ordered pairs. -/
theorem classify : ∀ a b : Fin 10,
  36 ∣ (205+10*a.val)*(130+b.val) ↔
  (a.val=2 ∧ b.val=2) ∨ (a.val=2 ∧ b.val=6) ∨ (a.val=5 ∧ b.val=2) ∨ (a.val=8 ∧ b.val=2) := by decide
#print axioms classify
end LeanMathProofs.Range1201_1250.N1243

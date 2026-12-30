import Mathlib
/-! INTEGERS26A A17 Proposition3(a), printed p6. Separate precise correction: three deleted pairs each yield 15 not the printed16, with exact missing supports. No claim about entire paper. -/
namespace LeanMathProofs.Corrections.C0067
def sd (A : Finset ℕ) := (A ×ˢ A).image fun x=>x.1+2*x.2
def A (x y : ℕ) := (Finset.range 7) \ {x,y}
theorem support13 : sd (A 1 3) = Finset.range 19 \ {1,3,7,11} := by decide
theorem support35 : sd (A 3 5) = Finset.range 19 \ {7,11,15,17} := by decide
theorem support15 : sd (A 1 5) = Finset.range 19 \ {1,5,13,17} := by decide
theorem corrected : (sd (A 1 3)).card=15 ∧ (sd (A 3 5)).card=15 ∧ (sd (A 1 5)).card=15 := by decide
theorem printed_false : ¬((sd (A 1 3)).card=16) ∧ ¬((sd (A 3 5)).card=16) ∧ ¬((sd (A 1 5)).card=16) := by decide
#print axioms LeanMathProofs.Corrections.C0067.support13
#print axioms LeanMathProofs.Corrections.C0067.support35
#print axioms LeanMathProofs.Corrections.C0067.support15
#print axioms LeanMathProofs.Corrections.C0067.corrected
#print axioms LeanMathProofs.Corrections.C0067.printed_false
end LeanMathProofs.Corrections.C0067

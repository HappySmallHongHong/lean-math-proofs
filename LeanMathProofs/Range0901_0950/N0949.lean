import Mathlib.Tactic
/-! Andy Liu, Heaven and Earth, Mathematics Competitions 25(2) (2012), Earthly P14.
a,...,g count fishermen with exactly one through seven fish. -/
namespace LeanMathProofs.Range0901_0950.N0949
def Fits (a b c d e f g : ℕ) : Prop :=
  a=30 ∧ a+b=65 ∧ a+b+c=80 ∧ a+b+c+d=87 ∧
  a+b+c+d+e=95 ∧ a+b+c+d+e+f=98 ∧ a+b+c+d+e+f+g=100
theorem histogram (a b c d e f g : ℕ) :
  Fits a b c d e f g ↔ a=30 ∧ b=35 ∧ c=15 ∧ d=7 ∧ e=8 ∧ f=3 ∧ g=2 := by
  unfold Fits
  omega
theorem total (a b c d e f g : ℕ) (h : Fits a b c d e f g) :
    a+2*b+3*c+4*d+5*e+6*f+7*g=245 := by
  have q:=(histogram a b c d e f g).mp h
  omega
#print axioms histogram
#print axioms total
end LeanMathProofs.Range0901_0950.N0949

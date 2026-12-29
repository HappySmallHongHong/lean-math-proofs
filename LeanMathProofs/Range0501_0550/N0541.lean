import Mathlib.Tactic.IntervalCases
/-! Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2026/2026FermatContest.html
Q20. Three rows and four columns with one common sum s. First row
(a,7,b,3), second (4,e,c,f), third (g,-1,h,d). Determine c-d.
Summing by rows/columns forces s=0. -/
namespace LeanMathProofs.Range0501_0550.N0541
def config (a b c d e f g h s : ℤ) : Prop :=
  a+7+b+3=s ∧ 4+e+c+f=s ∧ g-1+h+d=s ∧
  a+4+g=s ∧ 7+e-1=s ∧ b+c+h=s ∧ 3+f+d=s
theorem difference (a b c d e f g h s : ℤ) (hc : config a b c d e f g h s) :
    s=0 ∧ c-d=5 := by
  unfold config at hc
  omega
theorem attainable : config 0 (-10) 5 0 (-6) (-3) (-4) 5 0 := by
  unfold config
  decide
#print axioms difference
#print axioms attainable
end LeanMathProofs.Range0501_0550.N0541

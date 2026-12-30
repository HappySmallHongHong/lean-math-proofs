import Mathlib

/- DowellJarrattIllinoisStep — Dowell Jarratt BIT1971 pp168–170 modified regula falsi retained opposite f/2
Actual rational quadratic root bracket, exact first secant and next ordinary/Illinois stale-endpoint weighting switch; no convergence performance claim.
https://personal.math.ubc.ca/~loew/mech2/Dowell%2BJarratt.pdf -/
namespace LeanMathProofs.Range1951_2000.N1951
def f (x : ℚ) := x^2-2
def sec (a b fa fb : ℚ) := (a*fb-b*fa)/(fb-fa)
theorem first : f 2=2 ∧ f 1= -1 ∧ sec 2 1 (f 2) (f 1)=4/3 ∧ f (4/3)= -2/9 := by norm_num [f,sec]
theorem branch_change :
    sec 2 (4/3) (f 2) (f (4/3))=7/5 ∧ f (7/5) < 0 ∧
    sec 2 (4/3) (f 2/2) (f (4/3))=16/11 ∧ 0 < f (16/11) := by norm_num [f,sec]
theorem brackets : (1:ℚ)<4/3 ∧ (4/3:ℚ)<7/5 ∧ (7/5:ℚ)<16/11 ∧ (16/11:ℚ)<2 := by norm_num
#print axioms first
#print axioms branch_change
#print axioms brackets
end LeanMathProofs.Range1951_2000.N1951

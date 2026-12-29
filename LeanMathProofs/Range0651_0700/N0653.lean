import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
/-! Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2018/2018FermatContest.pdf#page=4
Q17. Normalize square P=(0,0), Q=(2,0), R=(2,2), S=(0,2).
M=(1,2), N=(2,1). The cosine via dot product divided by norms. -/
namespace LeanMathProofs.Range0651_0700.N0653
noncomputable def cosine (a b c d : ℝ) : ℝ :=
  (a*c+b*d)/(Real.sqrt (a^2+b^2)*Real.sqrt (c^2+d^2))
theorem answer : cosine 1 2 2 1=4/5 := by
  norm_num [cosine]
#print axioms answer
end LeanMathProofs.Range0651_0700.N0653

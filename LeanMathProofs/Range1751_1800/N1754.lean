import Mathlib

/- BurtTwoAlterConstraint — Burt 2004 Structural Holes and Good Ideas, PDF p15 note6 normalized dyadic squared direct+indirect constraint
Undirected weighted ego with two alters; positive direct and mutual alter ties strictly increase constraint above direct-square baseline; equal triangle gives 9/8>1, no alter link gives1/2. Pure abstract graph.
https://snap.stanford.edu/class/cs224w-readings/Burt04StructureHole.pdf -/

namespace LeanMathProofs.Range1751_1800.N1754
noncomputable section
-- Burt 2004 n.6: weighted undirected ego with two alters.
-- x,y positive ego edges; z nonnegative alter-alter edge.
def directA (x y : ℝ) := x/(x+y)
def directB (x y : ℝ) := y/(x+y)
def constraint (x y z : ℝ) :=
 (directA x y+directB x y*(z/(y+z)))^2 +
 (directB x y+directA x y*(z/(x+z)))^2
theorem strict_indirect (x y z : ℝ) (hx : 0<x) (hy : 0<y) (hz : 0<z) :
 (directA x y)^2+(directB x y)^2<constraint x y z := by
 have ha : 0<directA x y := by unfold directA; positivity
 have hb : 0<directB x y := by unfold directB; positivity
 have hc : 0<directB x y*(z/(y+z)) := by positivity
 have hd : 0<directA x y*(z/(x+z)) := by positivity
 unfold constraint
 nlinarith [mul_pos ha hc,mul_pos hb hd,sq_nonneg (directB x y*(z/(y+z))),
 sq_nonneg (directA x y*(z/(x+z)))]
theorem triangle_witness : constraint 1 1 1=9/8 ∧ 1<constraint 1 1 1 ∧
 constraint 1 1 0=1/2 := by norm_num [constraint,directA,directB]
#print axioms strict_indirect
#print axioms triangle_witness
end
end LeanMathProofs.Range1751_1800.N1754

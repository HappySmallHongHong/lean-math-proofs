import Mathlib.Tactic

namespace LeanMathProofs.Range1351_1400.N1353
/-! UKMT Cayley2026 Q1. Money transfers between C,H,M: after C gives H one pound H has thrice C; after H gives M one M has twice H; after M gives C one C has one quarter M.
Official problem: https://ukmt.org.uk/wp-content/uploads/2026/03/Cayley_Paper_2026.pdf#page=3 -/
theorem classify (c h m : ℝ)
    (h1 : h+1=3*(c-1)) (h2 : m+1=2*(h-1)) (h3 : 4*(c+1)=m-1) :
    c=8 ∧ h=20 ∧ m=37 ∧ (m+2)/(c+h-2)=3/2 := by
  have hc : c=8 := by linarith
  have hh : h=20 := by linarith
  have hm : m=37 := by linarith
  norm_num [hc,hh,hm]
#print axioms classify
end LeanMathProofs.Range1351_1400.N1353

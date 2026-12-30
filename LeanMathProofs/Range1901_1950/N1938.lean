import Mathlib

/- WatsonWheelerFourRanks — CRAN circular WatsonWheelerTestRad lines100–122 k=2 formula
Four cardinal rank vectors, twice the Watson Wheeler statistic for two equal groups, adjacency/opposition and cyclic rank/group exchange invariance; no small-sample p-value.
https://raw.githubusercontent.com/cran/circular/master/R/watson.wheeler.test.R -/
namespace LeanMathProofs.Range1901_1950.N1938
def cs : Fin 4 → ℤ := ![0,-1,0,1]
def sn : Fin 4 → ℤ := ![1,0,-1,0]
def W2 (i j : Fin 4) : ℤ := 3*((cs i+cs j)^2+(sn i+sn j)^2)
theorem rank_score_geometry : ∀ i j : Fin 4, i ≠ j → W2 i j=0 ∨ W2 i j=6 := by decide
theorem adjacent_vs_opposite : W2 0 1=6 ∧ W2 0 2=0 := by decide
theorem orbit_invariance : ∀ i j : Fin 4, W2 (i+1) (j+1)=W2 i j ∧ W2 i j=W2 j i := by decide
def W (i j : Fin 4) : ℚ := (W2 i j:ℚ)/2
theorem exact_scores : W 0 1=3 ∧ W 0 2=0 := by
  rw [W,W,adjacent_vs_opposite.1,adjacent_vs_opposite.2]
  norm_num
theorem angular_scores : Real.cos (Real.pi/2)=0 ∧ Real.sin (Real.pi/2)=1 ∧
    Real.cos Real.pi= -1 ∧ Real.sin Real.pi=0 := by simp
#print axioms rank_score_geometry
#print axioms adjacent_vs_opposite
#print axioms orbit_invariance
#print axioms exact_scores
#print axioms angular_scores
end LeanMathProofs.Range1901_1950.N1938

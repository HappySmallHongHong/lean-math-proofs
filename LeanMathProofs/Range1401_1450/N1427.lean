import Mathlib
noncomputable section
namespace LeanMathProofs.Range1401_1450.N1427
-- Ordered points 0,a,a+g,a+g+b. Min between-cluster distance / max cluster diameter.
def contiguous (a g b : ℝ) := g/max a b
def crossed (a g b : ℝ) := min a (min g b)/(g+max a b)

theorem wellSeparated_preferred (a g b : ℝ) (ha : 0 < a) (_hb : 0 < b)
    (hg : max a b < g) : crossed a g b < 1 ∧ 1 < contiguous a g b := by
  have hm : 0 < max a b := lt_of_lt_of_le ha (le_max_left _ _)
  have hg0 : 0 < g := lt_trans hm hg
  have hd : 0 < g+max a b := by positivity
  have hmin : min a (min g b) ≤ a := min_le_left _ _
  have ham : a ≤ max a b := le_max_left _ _
  unfold crossed contiguous
  exact ⟨(div_lt_iff₀ hd).2 (by linarith), (lt_div_iff₀ hm).2 (by linarith)⟩

theorem separated_witness : contiguous 1 4 2=2 ∧ crossed 1 4 2=1/6 := by
  norm_num [contiguous,crossed,max_def,min_def]

theorem weak_separation_contrast : contiguous 2 1 3 < 1 := by
  norm_num [contiguous,max_def]
#print axioms wellSeparated_preferred
#print axioms separated_witness
#print axioms weak_separation_contrast
end LeanMathProofs.Range1401_1450.N1427

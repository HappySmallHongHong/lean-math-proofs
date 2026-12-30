import Mathlib

/- KleinbergBurstCost — Kleinberg Bursty and Hierarchical Structure in Streams, §2 printed p8 transition cost
One-sided upward level-transition cost γ log n times positive increase, triangle inequality, equality on monotone levels and strict detour witness; no stream optimization or empirical conclusions.
https://www.cs.cornell.edu/home/kleinber/bhs.pdf -/

namespace LeanMathProofs.Range1751_1800.N1759
noncomputable section
-- Kleinberg section 2: upward transition (j-i) * gamma * log n; downward free.
def cost (γ n : ℝ) (i j : ℕ) := γ*Real.log n*max 0 ((j:ℝ)-(i:ℝ))
theorem triangle (γ n : ℝ) (i j k : ℕ) (hg : 0<γ) (hn : 1<n) :
 cost γ n i k ≤ cost γ n i j+cost γ n j k := by
 have hp : 0≤γ*Real.log n := mul_nonneg (le_of_lt hg) (Real.log_nonneg (le_of_lt hn))
 unfold cost
 rw [←mul_add]
 apply mul_le_mul_of_nonneg_left _ hp
 apply max_le
 · exact add_nonneg (le_max_left _ _) (le_max_left _ _)
 · linarith [le_max_right (0:ℝ) ((j:ℝ)-(i:ℝ)),le_max_right (0:ℝ) ((k:ℝ)-(j:ℝ))]
theorem monotone_exact (γ n : ℝ) (i j k : ℕ) (h : i≤j) (h' : j≤k) :
 cost γ n i k=cost γ n i j+cost γ n j k := by
 have hi : (i:ℝ)≤j := by exact_mod_cast h
 have hj : (j:ℝ)≤k := by exact_mod_cast h'
 unfold cost
 rw [max_eq_right (by linarith : 0≤(k:ℝ)-(i:ℝ)),max_eq_right (by linarith : 0≤(j:ℝ)-(i:ℝ)),max_eq_right (by linarith : 0≤(k:ℝ)-(j:ℝ))]
 ring
theorem reversal_penalty (γ n : ℝ) (hg : 0<γ) (hn : 1<n) :
 cost γ n 0 2+cost γ n 2 1 > cost γ n 0 1 := by
 have hp := mul_pos hg (Real.log_pos hn)
 unfold cost
 norm_num
 linarith
#print axioms triangle
#print axioms monotone_exact
#print axioms reversal_penalty
end
end LeanMathProofs.Range1751_1800.N1759

import Mathlib
noncomputable section
namespace LeanMathProofs.Range1601_1650.N1635

def quantile (l p : ℝ) := (p^l-(1-p)^l)/l
theorem reflection (l p : ℝ) : quantile l (1-p) = -quantile l p := by
  unfold quantile
  rw [show 1-(1-p)=p by ring]
  ring
theorem central_zero (l : ℝ) : quantile l (1/2)=0 := by
  unfold quantile
  rw [show (1:ℝ)-1/2=1/2 by ring,sub_self,zero_div]
theorem monotone_positive_shape (l p q : ℝ) (hl : 0<l) (hp : 0≤p) (hpq : p≤q) (hq : q≤1) :
    quantile l p ≤ quantile l q := by
  have h1 := Real.rpow_le_rpow hp hpq (le_of_lt hl)
  have h2 := Real.rpow_le_rpow (show 0≤1-q by linarith) (show 1-q≤1-p by linarith) (le_of_lt hl)
  unfold quantile
  exact (div_le_div_iff_of_pos_right hl).2 (by linarith)
#print axioms reflection
#print axioms central_zero
#print axioms monotone_positive_shape
end LeanMathProofs.Range1601_1650.N1635

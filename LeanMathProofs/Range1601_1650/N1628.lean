import Mathlib
noncomputable section
namespace LeanMathProofs.Range1601_1650.N1628

-- Ordered Bernoulli margins p ≤ q: maximal covariance is p(1-q).
def scalability (p q joint : ℝ) := (joint-p*q)/(p*(1-q))
theorem covariance_limits (p q joint : ℝ) (hp : 0 < p) (hq : q < 1) (hj : joint ≤ p) :
    scalability p q joint ≤ 1 ∧ (scalability p q joint = 1 ↔ joint=p) := by
  have hd : 0 < p*(1-q) := mul_pos hp (sub_pos.2 hq)
  unfold scalability
  constructor
  · apply (div_le_iff₀ hd).2; nlinarith only [hj]
  · rw [div_eq_iff (ne_of_gt hd)]
    constructor <;> intro h <;> nlinarith only [h]
theorem sign_threshold (p q joint : ℝ) (hp : 0 < p) (hq : q < 1) :
    0 ≤ scalability p q joint ↔ p*q ≤ joint := by
  have hd : 0 < p*(1-q) := mul_pos hp (sub_pos.2 hq)
  unfold scalability
  rw [le_div_iff₀ hd]
  simp
#print axioms covariance_limits
#print axioms sign_threshold
end LeanMathProofs.Range1601_1650.N1628

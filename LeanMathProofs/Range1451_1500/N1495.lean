import Mathlib
/-! Peeters, Lensvelt-Mulders, Lasthuizen, binary forced randomized-response model Eq1–4.
Source: https://arxiv.org/pdf/1909.11566#page=3
One-response exact mean and variance using the actual Bernoulli two-point probabilities. -/
namespace LeanMathProofs.Range1451_1500.N1495
noncomputable def yesProb (p q prevalence : ℝ) := p*prevalence+q
noncomputable def decoded (p q z : ℝ) := (z-q)/p
theorem unbiased (p q pi : ℝ) (hp : 0 < p) :
    yesProb p q pi * decoded p q 1 + (1-yesProb p q pi)*decoded p q 0 = pi := by
  unfold yesProb decoded
  field_simp
  ring
theorem variance_formula (p q pi : ℝ) (hp : 0 < p) :
    yesProb p q pi * (decoded p q 1-pi)^2 + (1-yesProb p q pi)*(decoded p q 0-pi)^2 =
      (yesProb p q pi)*(1-yesProb p q pi)/p^2 := by
  unfold yesProb decoded
  field_simp
  ring
theorem prevalence_identifiable (p q x y : ℝ) (hp : 0 < p)
    (h : yesProb p q x = yesProb p q y) : x=y := by
  unfold yesProb at h
  exact (mul_right_inj' hp.ne').mp (by linarith)
#print axioms unbiased
#print axioms variance_formula
#print axioms prevalence_identifiable
end LeanMathProofs.Range1451_1500.N1495

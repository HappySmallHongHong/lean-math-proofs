import Mathlib
/-! Chang & Ying 2009, (4.1)–(4.2), transformed positive coordinate t = exp(a(theta-b)).
Source: https://arxiv.org/pdf/0906.1859#page=14 -/
namespace LeanMathProofs.Range1501_1550.N1516
noncomputable def info (a c t : ℝ) := (1-c)*a^2*t^2/((c+t)*(1+t)^2)
noncomputable def optimum (c : ℝ) := (1+Real.sqrt (1+8*c))/2
theorem optimum_maximizes (a c t : ℝ) (_ha : 0 < a) (hc : 0 ≤ c) (hc1 : c < 1) (ht : 0 < t) :
    info a c t ≤ info a c (optimum c) := by
  let u := optimum c
  have hs : 0 ≤ 1+8*c := by positivity
  have hsq := Real.sq_sqrt hs
  have hu : 1 ≤ u := by
    have H : Real.sqrt 1 ≤ Real.sqrt (1+8*c) := Real.sqrt_le_sqrt (by linarith)
    rw [Real.sqrt_one] at H
    dsimp [u,optimum]
    linarith
  have E : c = (u^2-u)/2 := by dsimp [u,optimum]; nlinarith
  change info a c t ≤ info a c u
  unfold info
  have hu0 : 0 < u := by linarith
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have F : u^2*((c+t)*(1+t)^2) - t^2*((c+u)*(1+u)^2) =
      u*(t-u)^2*(2*t*u+u-1)/2 := by rw [E]; ring
  have P : 0 ≤ 2*t*u+u-1 := by nlinarith [mul_nonneg ht.le hu0.le]
  have Fpos : 0 ≤ u*(t-u)^2*(2*t*u+u-1)/2 := by positivity
  have K : 0 ≤ (1-c)*a^2 := mul_nonneg (by linarith) (sq_nonneg a)
  have X := mul_nonneg K (show 0 ≤ u^2*((c+t)*(1+t)^2)-t^2*((c+u)*(1+u)^2) by rw [F]; exact Fpos)
  nlinarith
#print axioms optimum_maximizes
end LeanMathProofs.Range1501_1550.N1516

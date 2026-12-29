import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic
/- Bennett, Meaningful inequalities, JMI (2007), Proposition 4 Eq.53 p.458,
   https://files.ele-math.com/articles/jmi-01-39.pdf#page=10. Source sequence
   shifted to start at zero. -/
namespace LeanMathProofs.Range0651_0700.N0687
theorem solution (a : ℕ→ℝ) (ha : ∀ n,0<a n)
    (h : Monotone (fun n : ℕ => ((n+1:ℕ):ℝ)*(a (n+1)/a n-1))) :
    Monotone (fun n : ℕ => (a (n+1)/a n)^(n+1)) := by
  apply monotone_nat_of_le_succ
  intro n
  let t : ℝ := ((n+1:ℕ):ℝ)/((n+2:ℕ):ℝ)
  let x := a (n+1)/a n
  let y := a (n+2)/a (n+1)
  have hx : 0<x := div_pos (ha _) (ha _)
  have hy : 0<y := div_pos (ha _) (ha _)
  have ht : 0≤t := by dsimp [t]; positivity
  have ht' : t≤1 := by dsimp [t]; apply (div_le_iff₀ (by positivity)).2; push_cast; linarith
  have H := h (Nat.le_succ n)
  change ((n+1:ℕ):ℝ)*(x-1)≤((n+2:ℕ):ℝ)*(y-1) at H
  have hxy : t*x+(1-t)≤y := by
    dsimp [t]
    have hn : 0 < ((n+2:ℕ):ℝ) := by positivity
    have eq : (((n+1:ℕ):ℝ)/((n+2:ℕ):ℝ)*x+(1-((n+1:ℕ):ℝ)/((n+2:ℕ):ℝ)))*((n+2:ℕ):ℝ) = ((n+1:ℕ):ℝ)*x+((n+2:ℕ):ℝ)-((n+1:ℕ):ℝ) := by field_simp; ring
    apply (le_of_mul_le_mul_right ?_ hn)
    rw [eq]
    nlinarith
  have ham := Real.geom_mean_le_arith_mean2_weighted ht (sub_nonneg.mpr ht') hx.le (show 0≤(1:ℝ) by norm_num) (show t+(1-t)=1 by ring)
  simp only [Real.one_rpow, mul_one] at ham
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hx.le _) (ham.trans hxy) (show 0≤((n+2:ℕ):ℝ) by positivity)
  rw [←Real.rpow_mul hx.le, show t*((n+2:ℕ):ℝ)=((n+1:ℕ):ℝ) by dsimp [t]; field_simp, Real.rpow_natCast, Real.rpow_natCast] at hpow
  exact hpow
#print axioms solution
end LeanMathProofs.Range0651_0700.N0687

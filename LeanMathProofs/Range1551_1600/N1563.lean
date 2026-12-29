import Mathlib
namespace LeanMathProofs.Range1551_1600.N1563

def prob (β p : ℝ) : ℕ → ℝ
  | 0 => p
  | n + 1 => (1 - β) * prob β p n

theorem zeroDemandProbability (β p : ℝ) (n : ℕ) :
    prob β p n = (1 - β)^n * p := by
  induction n with
  | zero => simp [prob]
  | succ n ih => simp [prob, ih, pow_succ]; ring

theorem zeroDemandForecast (β p z : ℝ) (n : ℕ) :
    z * prob β p n = (1 - β)^n * (z * p) := by
  rw [zeroDemandProbability]; ring

theorem forecastNonnegativeAndDecay (β p z : ℝ)
    (hb : 0 ≤ β) (hb' : β ≤ 1) (hp : 0 ≤ p) (hz : 0 ≤ z) (n : ℕ) :
    0 ≤ z * prob β p n ∧ z * prob β p (n+1) ≤ z * prob β p n := by
  have h : 0 ≤ prob β p n := by rw [zeroDemandProbability]; exact mul_nonneg (pow_nonneg (sub_nonneg.mpr hb') _) hp
  constructor
  · positivity
  · change z * ((1 - β) * prob β p n) ≤ z * prob β p n
    have h' : 0 ≤ β * (z * prob β p n) := by positivity
    nlinarith
#print axioms zeroDemandProbability
#print axioms zeroDemandForecast
#print axioms forecastNonnegativeAndDecay
end LeanMathProofs.Range1551_1600.N1563

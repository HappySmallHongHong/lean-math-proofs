import Mathlib.Tactic

/-! Laibson, Golden Eggs and Hyperbolic Discounting, QJE 112 (1997),
443–478, equation (1), p.449, doi:10.1162/003355397555253.
Two single positive utility rewards at t+1 and t+2 with discount
weights βδ^k for k≥1, immediate weight 1. -/
namespace LeanMathProofs.Range1251_1300.N1254
def Valid (β δ : ℝ) : Prop := 0<β ∧ β≤1 ∧ 0<δ ∧ δ≤1
noncomputable def todayEarlier (β δ x : ℝ) := β*δ*x
noncomputable def todayLater (β δ y : ℝ) := β*δ^2*y
noncomputable def tomorrowLater (β δ y : ℝ) := β*δ*y

theorem reversal_iff {β δ x y : ℝ} (h : Valid β δ) :
    (todayEarlier β δ x < todayLater β δ y ∧ tomorrowLater β δ y < x) ↔
      β*δ*y < x ∧ x < δ*y := by
  have hp : 0<β*δ := mul_pos h.1 h.2.2.1
  unfold todayEarlier todayLater tomorrowLater
  rw [show β*δ^2*y=(β*δ)*(δ*y) by ring]
  rw [mul_lt_mul_left hp]
  tauto

theorem no_reversal_exponential {δ x y : ℝ} (hd : 0<δ) (hδ : δ≤1) :
    ¬ (todayEarlier 1 δ x < todayLater 1 δ y ∧ tomorrowLater 1 δ y < x) := by
  rw [reversal_iff ⟨by norm_num,by norm_num,hd,hδ⟩]
  intro hh
  norm_num at hh
  linarith [hh.1, hh.2]

theorem nontrivial_model : Valid (1/2) (4/5) ∧
    todayEarlier (1/2) (4/5) 3 < todayLater (1/2) (4/5) 5 ∧
    tomorrowLater (1/2) (4/5) 5 < 3 := by
  norm_num [Valid,todayEarlier,todayLater,tomorrowLater]
#print axioms reversal_iff
#print axioms no_reversal_exponential
#print axioms nontrivial_model
end LeanMathProofs.Range1251_1300.N1254

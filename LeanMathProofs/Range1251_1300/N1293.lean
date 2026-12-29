import Mathlib.Tactic
/-! Camerer–Ho (1999), Experience-weighted attraction learning in
normal form games, Econometrica 67, 827–874, Section 2.
One-step chosen and foregone strategy attractions: discount φ,
experience discount ρ, weighting δ of foregone payoff. Positive
experience and nonnegative discount rates. No choice rule assumed. -/
namespace LeanMathProofs.Range1251_1300.N1293
noncomputable def experience (ρ n : ℝ) := ρ*n+1
noncomputable def chosen (ρ φ n a p : ℝ) := (φ*n*a+p)/experience ρ n
noncomputable def foregone (ρ φ δ n a p : ℝ) := (φ*n*a+δ*p)/experience ρ n

theorem attraction_gap {ρ φ δ n a b p q : ℝ} (hρ : 0≤ρ) (hn : 0≤n) :
    chosen ρ φ n a p-foregone ρ φ δ n b q=
      (φ*n*(a-b)+p-δ*q)/experience ρ n := by
  have h : 0<experience ρ n := by unfold experience; positivity
  unfold chosen foregone
  field_simp
  ring

theorem hypothetical_discount {ρ φ δ n a p : ℝ} (hρ : 0≤ρ) (hn : 0≤n)
    (hδ : δ<1) (hp : 0<p) :
    foregone ρ φ δ n a p<chosen ρ φ n a p := by
  have hh : 0<experience ρ n := by unfold experience; positivity
  unfold chosen foregone
  apply (div_lt_div_iff_of_pos_right hh).2
  nlinarith [mul_pos (sub_pos.mpr hδ) hp]

theorem weighted_average_bounds {ρ n a p : ℝ} (hρ : 0≤ρ) (hn : 0≤n)
    (h : a≤p) : a≤chosen ρ ρ n a p ∧ chosen ρ ρ n a p≤p := by
  have hh : 0<experience ρ n := by unfold experience; positivity
  unfold chosen
  constructor
  · apply (le_div_iff₀ hh).2
    unfold experience
    nlinarith
  · apply (div_le_iff₀ hh).2
    unfold experience
    nlinarith [mul_nonneg (mul_nonneg hρ hn) (sub_nonneg.mpr h)]

theorem constant_payoff_drift {ρ φ n p : ℝ}
    (hρ : 0≤ρ) (hn : 0<n) (hp : 0<p) (hφ : ρ<φ) :
    p<chosen ρ φ n p p := by
  have hh : 0<experience ρ n := by unfold experience; positivity
  unfold chosen
  apply (lt_div_iff₀ hh).2
  unfold experience
  nlinarith [mul_pos (mul_pos (sub_pos.mpr hφ) hn) hp]

theorem witness :
    chosen 1 1 2 1 4=2 ∧ foregone 1 1 (1/4) 2 1 4=1 := by
  norm_num [chosen,foregone,experience]
#print axioms attraction_gap
#print axioms hypothetical_discount
#print axioms weighted_average_bounds
#print axioms constant_payoff_drift
#print axioms witness
end LeanMathProofs.Range1251_1300.N1293

import Mathlib.Tactic
/-! McNemar (1947), Note on the Sampling Error of the Difference Between
Correlated Proportions or Percentages, Psychometrika 12,153–157,
doi:10.1007/BF02295996. Uncorrected chi-square statistic for
nonnegative discordant counts b,c, b+c>0; no asymptotic inference claim. -/
namespace LeanMathProofs.Range1251_1300.N1256
noncomputable def Q (b c : ℝ) := (b-c)^2/(b+c)

theorem sharp_bound {b c : ℝ} (hb : 0≤b) (hc : 0≤c) (h : 0<b+c) :
    0≤Q b c ∧ Q b c≤b+c ∧ (Q b c=b+c ↔ b=0 ∨ c=0) := by
  unfold Q
  refine ⟨by positivity,?_,?_⟩
  · apply (div_le_iff₀ h).2; nlinarith [mul_nonneg hb hc]
  · rw [div_eq_iff h.ne']
    constructor
    · intro hh
      have hz : b*c=0 := by nlinarith
      exact mul_eq_zero.mp hz
    · rintro (hh|hh) <;> rw [hh] <;> ring

theorem swap (b c : ℝ) : Q b c=Q c b := by
  unfold Q
  rw [add_comm c b, show (c-b)^2=(b-c)^2 by ring]

theorem nontrivial_model : Q 9 3=3 ∧ Q 12 0=12 ∧ Q 6 6=0 := by
  norm_num [Q]
#print axioms sharp_bound
#print axioms swap
#print axioms nontrivial_model
end LeanMathProofs.Range1251_1300.N1256

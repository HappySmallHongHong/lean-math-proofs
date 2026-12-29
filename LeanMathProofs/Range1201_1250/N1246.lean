import Mathlib.Tactic

/-! Davidson, On Extending the Bradley-Terry Model to Accommodate Ties
in Paired Comparison Experiments, JASA 65 (1970), 317–328,
doi:10.1080/01621459.1970.10481082. Strengths a²,b² with positive roots,
tie factor ν≥0 and tied outcome weight νab. -/
namespace LeanMathProofs.Range1201_1250.N1246
noncomputable def denom (a b ν : ℝ) : ℝ := a^2+b^2+ν*a*b
noncomputable def win (a b ν : ℝ) : ℝ := a^2/denom a b ν
noncomputable def tie (a b ν : ℝ) : ℝ := (ν*a*b)/denom a b ν

theorem denom_pos {a b ν : ℝ} (ha : 0<a) (hb : 0<b) (hν : 0≤ν) :
    0<denom a b ν := by unfold denom; positivity

theorem normalize {a b ν : ℝ} (ha : 0<a) (hb : 0<b) (hν : 0≤ν) :
    win a b ν+win b a ν+tie a b ν=1 := by
  have hd := (denom_pos ha hb hν).ne'
  have hswap : denom b a ν=denom a b ν := by unfold denom; ring
  unfold win tie
  rw [hswap]
  field_simp
  simp [denom]

theorem tie_bound {a b ν : ℝ} (ha : 0<a) (hb : 0<b) (hν : 0≤ν) :
    tie a b ν ≤ ν/(2+ν) := by
  unfold tie
  apply (div_le_div_iff₀ (denom_pos ha hb hν) (by linarith)).2
  unfold denom
  nlinarith [mul_nonneg hν (sq_nonneg (a-b))]

theorem tie_bound_eq_iff {a b ν : ℝ} (ha : 0<a) (hb : 0<b) (hν : 0<ν) :
    tie a b ν = ν/(2+ν) ↔ a=b := by
  have hden := (denom_pos ha hb hν.le).ne'
  have h2 : 2+ν ≠ 0 := by linarith
  constructor
  · intro h
    unfold tie at h
    have hcross := (div_eq_div_iff hden h2).mp h
    unfold denom at hcross
    have hz : ν*(a-b)^2=0 := by linear_combination -hcross
    rcases mul_eq_zero.mp hz with hv|hs
    · exact False.elim (hν.ne' hv)
    · nlinarith [sq_nonneg (a-b)]
  · intro h
    subst b
    unfold tie
    apply (div_eq_div_iff hden h2).2
    unfold denom
    ring

theorem nontrivial_model : tie 1 1 2 = (1/2 : ℝ) ∧ win 1 1 2 = 1/4 := by
  norm_num [tie, win, denom]
#print axioms denom_pos
#print axioms normalize
#print axioms tie_bound
#print axioms tie_bound_eq_iff
#print axioms nontrivial_model
end LeanMathProofs.Range1201_1250.N1246

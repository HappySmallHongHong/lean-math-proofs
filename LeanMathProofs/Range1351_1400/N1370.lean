import Mathlib.Tactic
/-! Equitable threat score / Gilbert skill score. For table a hits,
b false alarms, c misses, d correct negatives, the chance-corrected
ratio after multiplying both terms by sample total N is (ad−bc)/D. -/
namespace LeanMathProofs.Range1351_1400.N1370
noncomputable def total (a b c d : ℝ) := a+b+c+d
noncomputable def numerator (a b c d : ℝ) := a*d-b*c
noncomputable def denominator (a b c d : ℝ) :=
  numerator a b c d+(b+c)*total a b c d
noncomputable def ets (a b c d : ℝ) := numerator a b c d/denominator a b c d
noncomputable def chance (a b c d : ℝ) := (a+b)*(a+c)/total a b c d

theorem chance_equivalence {a b c d : ℝ} (hT : 0<total a b c d)
    (hD : 0<denominator a b c d) :
    ets a b c d=(a-chance a b c d)/(a+b+c-chance a b c d) := by
  have h₁ : a-chance a b c d=numerator a b c d/total a b c d := by
    unfold chance numerator
    field_simp [hT.ne']
    unfold total
    ring
  have h₂ : a+b+c-chance a b c d=denominator a b c d/total a b c d := by
    unfold chance denominator numerator
    field_simp [hT.ne']
    unfold total
    ring
  rw [h₁,h₂]
  unfold ets
  field_simp [hT.ne',hD.ne']

theorem range {a b c d : ℝ} (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d)
    (hD : 0<denominator a b c d) : -1/3≤ets a b c d ∧ ets a b c d≤1 := by
  unfold ets
  constructor
  · apply (le_div_iff₀ hD).2
    unfold denominator numerator total
    nlinarith [sq_nonneg (b-c),mul_nonneg ha hd,mul_nonneg (add_nonneg hb hc) (add_nonneg ha hd)]
  · apply (div_le_iff₀ hD).2
    unfold denominator total
    nlinarith [mul_nonneg (add_nonneg hb hc) (add_nonneg (add_nonneg (add_nonneg ha hb) hc) hd)]

theorem endpoints : ets 0 1 1 0=-1/3 ∧ ets 1 0 0 1=1 := by
  norm_num [ets,denominator,numerator,total]
theorem chance_zero : ets 1 1 1 1=0 := by norm_num [ets,denominator,numerator,total]
#print axioms chance_equivalence
#print axioms range
#print axioms endpoints
#print axioms chance_zero
end LeanMathProofs.Range1351_1400.N1370

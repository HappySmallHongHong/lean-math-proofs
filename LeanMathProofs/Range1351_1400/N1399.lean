import Mathlib.Tactic
/-! Tone (2001), non-oriented slack-based measure (SBM), fractional
objective. Two inputs and two outputs; dimensionless normalized slacks.
No production-frontier optimization theorem. -/
namespace LeanMathProofs.Range1351_1400.N1399
noncomputable def score (a b c d : ℝ) := (1-(a+b)/2)/(1+(c+d)/2)

theorem sharp_range {a b c d : ℝ} (ha : 0≤a) (hb : 0≤b)
    (hab : a+b≤2) (hc : 0≤c) (hd : 0≤d) :
    0≤score a b c d ∧ score a b c d≤1 := by
  have hp : 0<1+(c+d)/2 := by positivity
  unfold score
  constructor
  · exact div_nonneg (by linarith) hp.le
  · apply (div_le_iff₀ hp).2
    linarith

theorem unit_score_iff {a b c d : ℝ} (ha : 0≤a) (hb : 0≤b)
    (hc : 0≤c) (hd : 0≤d) :
    score a b c d=1 ↔ a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
  have hp : 0<1+(c+d)/2 := by positivity
  unfold score
  rw [div_eq_iff hp.ne']
  constructor
  · intro h
    constructor
    · linarith
    constructor
    · linarith
    constructor <;> linarith
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    norm_num

theorem strict_input {a₁ a₂ b c d : ℝ} (ha : a₁<a₂)
    (hc : 0≤c) (hd : 0≤d) :
    score a₂ b c d<score a₁ b c d := by
  have hp : 0<1+(c+d)/2 := by positivity
  unfold score
  exact (div_lt_div_iff_of_pos_right hp).2 (by linarith)

theorem strict_output {a b c₁ c₂ d : ℝ} (hab : a+b<2)
    (hc : 0≤c₁) (hc' : c₁<c₂) (hd : 0≤d) :
    score a b c₂ d<score a b c₁ d := by
  have hp : 0<1-(a+b)/2 := by linarith
  have h₁ : 0<1+(c₁+d)/2 := by positivity
  have h₂ : 0<1+(c₂+d)/2 := by linarith
  unfold score
  exact (div_lt_div_iff₀ h₂ h₁).2 (mul_lt_mul_of_pos_left (by linarith) hp)

theorem witness : score (1/4) (1/4) (1/2) (1/2)=1/2 := by norm_num [score]
#print axioms sharp_range
#print axioms unit_score_iff
#print axioms strict_input
#print axioms strict_output
#print axioms witness
end LeanMathProofs.Range1351_1400.N1399

import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Cronbach (1951), Psychometrika 16, 297–334, Eq. (2) and Table 1.
Exact two-item covariance specialization. Positive variances and covariance
Cauchy bound represent a valid positive-semidefinite covariance matrix;
total score variance must be positive. -/
namespace LeanMathProofs.Range1151_1200.N1180
noncomputable section
structure Covariance where
  v1 : ℝ
  v2 : ℝ
  c : ℝ
  hv1 : 0 < v1
  hv2 : 0 < v2
  psd : c^2 ≤ v1*v2
  total_pos : 0 < v1+v2+2*c
def alpha (m : Covariance) : ℝ := 2*(1-(m.v1+m.v2)/(m.v1+m.v2+2*m.c))

theorem alpha_formula (m : Covariance) : alpha m = 4*m.c/(m.v1+m.v2+2*m.c) := by
  unfold alpha
  have h := ne_of_gt m.total_pos
  field_simp
  ring

theorem upper_one (m : Covariance) : alpha m ≤ 1 := by
  rw [alpha_formula, div_le_iff₀ m.total_pos]
  have h := m.psd
  have hsum : 0 < m.v1 + m.v2 := add_pos m.hv1 m.hv2
  by_contra! hh
  have hp : 0 < 2*m.c + (m.v1+m.v2) := by linarith
  have hm := mul_pos (show 0 < 2*m.c-(m.v1+m.v2) by linarith) hp
  nlinarith [sq_nonneg (m.v1-m.v2)]

theorem negative_iff (m : Covariance) : alpha m < 0 ↔ m.c < 0 := by
  rw [alpha_formula, div_lt_iff₀ m.total_pos]
  constructor <;> intro h <;> linarith

def model : Covariance := ⟨1,1,-1/2,by norm_num,by norm_num,by norm_num,by norm_num⟩
theorem model_negative : alpha model = -2 := by norm_num [alpha,model]

#print axioms alpha_formula
#print axioms upper_one
#print axioms negative_iff
#print axioms model_negative
end
end LeanMathProofs.Range1151_1200.N1180

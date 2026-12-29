import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
/-! Passing and Bablok (1983), A New Biometrical Procedure for Testing
the Equality of Measurements from Two Different Analytical Methods,
DOI10.1515/cclm.1983.21.11.709; no excluded or negative pairwise slopes,
three pairs of measurements strictly ordered on both coordinates.
The shifted median then agrees with the ordinary median. -/
noncomputable section
namespace LeanMathProofs.Range1101_1150.N1150
structure Measurements where
  x₁ : ℝ
  x₂ : ℝ
  x₃ : ℝ
  y₁ : ℝ
  y₂ : ℝ
  y₃ : ℝ
  x12 : x₁<x₂
  x23 : x₂<x₃
  y12 : y₁<y₂
  y23 : y₂<y₃
def slope12 (M : Measurements) := (M.y₂-M.y₁)/(M.x₂-M.x₁)
def slope23 (M : Measurements) := (M.y₃-M.y₂)/(M.x₃-M.x₂)
def slope13 (M : Measurements) := (M.y₃-M.y₁)/(M.x₃-M.x₁)
def swap (M : Measurements) : Measurements :=
  ⟨M.y₁,M.y₂,M.y₃,M.x₁,M.x₂,M.x₃,M.y12,M.y23,M.x12,M.x23⟩
theorem between (M : Measurements) :
    min (slope12 M) (slope23 M)≤slope13 M ∧ slope13 M≤max (slope12 M) (slope23 M) := by
  have hx:= sub_pos.mpr M.x12
  have hy:= sub_pos.mpr M.x23
  have hz:= sub_pos.mpr (lt_trans M.x12 M.x23)
  have h1 : slope12 M*(M.x₂-M.x₁)=M.y₂-M.y₁ := by unfold slope12; field_simp
  have h2 : slope23 M*(M.x₃-M.x₂)=M.y₃-M.y₂ := by unfold slope23; field_simp
  constructor
  · unfold slope13
    apply (le_div_iff₀ hz).2
    linarith [mul_le_mul_of_nonneg_right (min_le_left (slope12 M) (slope23 M)) hx.le,
      mul_le_mul_of_nonneg_right (min_le_right (slope12 M) (slope23 M)) hy.le]
  · unfold slope13
    apply (div_le_iff₀ hz).2
    linarith [mul_le_mul_of_nonneg_right (le_max_left (slope12 M) (slope23 M)) hx.le,
      mul_le_mul_of_nonneg_right (le_max_right (slope12 M) (slope23 M)) hy.le]
def estimate (M : Measurements) := slope13 M
theorem reciprocal (M : Measurements) : estimate (swap M)*estimate M=1 := by
  have hx: M.x₃-M.x₁≠0 := (sub_pos.mpr (lt_trans M.x12 M.x23)).ne'
  have hy: M.y₃-M.y₁≠0 := (sub_pos.mpr (lt_trans M.y12 M.y23)).ne'
  unfold estimate slope13 swap
  field_simp
def model : Measurements := ⟨0,1,3,0,2,3,by norm_num,by norm_num,by norm_num,by norm_num⟩
theorem concrete : slope12 model=2 ∧ slope23 model=1/2 ∧ estimate model=1 := by
  norm_num [slope12,slope23,estimate,slope13,model]
#print axioms between
#print axioms reciprocal
#print axioms model
#print axioms concrete
end LeanMathProofs.Range1101_1150.N1150

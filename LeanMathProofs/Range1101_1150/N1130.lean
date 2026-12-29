import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
/-! Hodges and Lehmann (1963), Estimates of Location Based on Rank Tests,
DOI10.1214/aoms/1177704172. One-sample location estimator: median of Walsh
averages including diagonal, exact sample size three. For ordered data
the middle two of six Walsh averages have closed form. -/
noncomputable section
namespace LeanMathProofs.Range1101_1150.N1130
structure OrderedSample where
  x : ℝ
  y : ℝ
  z : ℝ
  hxy : x≤y
  hyz : y≤z
def lowerMiddle (S : OrderedSample) := min S.y ((S.x+S.z)/2)
def upperMiddle (S : OrderedSample) := max S.y ((S.x+S.z)/2)
def estimate (S : OrderedSample) := (lowerMiddle S+upperMiddle S)/2
theorem middleOrder (S : OrderedSample) :
    S.x≤(S.x+S.y)/2 ∧ (S.x+S.y)/2≤lowerMiddle S ∧
    lowerMiddle S≤upperMiddle S ∧ upperMiddle S≤(S.y+S.z)/2 ∧
    (S.y+S.z)/2≤S.z := by
  unfold lowerMiddle upperMiddle
  refine ⟨by linarith [S.hxy],le_min (by linarith [S.hxy]) (by linarith [S.hyz]),?_,
    max_le (by linarith [S.hyz]) (by linarith [S.hxy]),by linarith [S.hyz]⟩
  exact le_trans (min_le_left _ _) (le_max_left _ _)
theorem closedForm (S : OrderedSample) : estimate S=(S.x+2*S.y+S.z)/4 := by
  unfold estimate lowerMiddle upperMiddle
  rw [min_add_max]
  ring
def transform (S : OrderedSample) (a b : ℝ) (ha:0≤a) : OrderedSample :=
  ⟨a*S.x+b,a*S.y+b,a*S.z+b,add_le_add_right (mul_le_mul_of_nonneg_left S.hxy ha) _,
    add_le_add_right (mul_le_mul_of_nonneg_left S.hyz ha) _⟩
theorem affineEquivariant (S : OrderedSample) (a b : ℝ) (ha:0≤a) :
    estimate (transform S a b ha)=a*estimate S+b := by
  rw [closedForm,closedForm]
  unfold transform
  ring
def model : OrderedSample := ⟨0,1,9,by norm_num,by norm_num⟩
theorem concrete : estimate model=11/4 := by rw [closedForm]; norm_num [model]
#print axioms middleOrder
#print axioms closedForm
#print axioms affineEquivariant
#print axioms concrete
end LeanMathProofs.Range1101_1150.N1130

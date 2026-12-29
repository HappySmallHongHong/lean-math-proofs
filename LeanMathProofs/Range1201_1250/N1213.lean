import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Rousseeuw JCAM 20 (1987), 53–65, section 2, silhouette for a point
in a nonsingleton cluster: a is mean within-cluster dissimilarity and b
is the minimum mean dissimilarity to another cluster. Both nonnegative,
max positive. The singleton convention is not included here. -/
namespace LeanMathProofs.Range1201_1250.N1213
noncomputable section
structure Profile where
  a : ℝ
  b : ℝ
  ha : 0 ≤ a
  hb : 0 ≤ b
  denom : 0 < max a b

def width (p : Profile) := (p.b-p.a)/max p.a p.b

theorem width_range (p : Profile) : -1 ≤ width p ∧ width p ≤ 1 := by
  unfold width
  constructor
  · apply (le_div_iff₀ p.denom).mpr
    have := le_max_left p.a p.b
    linarith [p.hb]
  · apply (div_le_iff₀ p.denom).mpr
    have := le_max_right p.a p.b
    linarith [p.ha]

theorem sign_criterion (p : Profile) : 0 < width p ↔ p.a < p.b := by
  unfold width
  exact div_pos_iff_of_pos_right p.denom |>.trans sub_pos

theorem swap_reverses (p q : Profile) (ha : q.a = p.b) (hb : q.b = p.a) :
    width q = -width p := by
  unfold width
  rw [ha,hb,max_comm p.b p.a]
  ring

def model : Profile := ⟨1,3,by norm_num,by norm_num,by norm_num⟩
theorem model_width : width model = 2/3 := by norm_num [width,model,max_def]

#print axioms width_range
#print axioms sign_criterion
#print axioms swap_reverses
#print axioms model_width
end
end LeanMathProofs.Range1201_1250.N1213

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Bland & Altman, "Measuring agreement in method comparison studies",
Stat Methods Med Res 8 (1999), 135–160. Mean difference and positive scale
summaries for paired readings; 95% limits estimator d±1.96 SD.
These are deterministic descriptive limits, no coverage theorem asserted. -/
namespace LeanMathProofs.Range1151_1200.N1166
noncomputable section
structure Summary where
  bias : ℝ
  sd : ℝ
  sd_nonneg : 0 ≤ sd

def lower (s : Summary) := s.bias - (196/100 : ℝ)*s.sd
def upper (s : Summary) := s.bias + (196/100 : ℝ)*s.sd
def reverse (s : Summary) : Summary := ⟨-s.bias,s.sd,s.sd_nonneg⟩

def withinTolerance (s : Summary) (t : ℝ) : Prop := -t ≤ lower s ∧ upper s ≤ t

theorem tolerance_iff (s : Summary) (t : ℝ) :
    withinTolerance s t ↔ |s.bias|+(196/100 : ℝ)*s.sd ≤ t := by
  unfold withinTolerance lower upper
  have he : |s.bias|+(196/100 : ℝ)*s.sd ≤ t ↔ |s.bias| ≤ t-(196/100 : ℝ)*s.sd := by
    constructor <;> intro h <;> linarith
  rw [he, abs_le]
  constructor
  · rintro ⟨h1,h2⟩
    constructor <;> linarith
  · rintro ⟨h1,h2⟩
    constructor <;> linarith

theorem reverse_invariant (s : Summary) (t : ℝ) :
    withinTolerance (reverse s) t ↔ withinTolerance s t := by
  rw [tolerance_iff,tolerance_iff]
  simp [reverse]

def model : Summary := ⟨1/2,1/2,by norm_num⟩
theorem model_not_agreement : ¬ withinTolerance model 1 ∧ withinTolerance model 2 := by
  norm_num [withinTolerance,lower,upper,model]

#print axioms tolerance_iff
#print axioms reverse_invariant
#print axioms model_not_agreement
end
end LeanMathProofs.Range1151_1200.N1166

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Ogryczak and Ruszczynski, EJOR 116 (1999) 33–50,
section on central semimoments: equally likely two ordered outcomes.
Risk score is mean minus a nonnegative multiple of the absolute lower
semideviation; the ordering theorem identifies its sharp multiplier range. -/
namespace LeanMathProofs.Range1201_1250.N1210
noncomputable section
structure Lottery where
  low : ℝ
  high : ℝ
  ordered : low ≤ high

def mean (x : Lottery) := (x.low+x.high)/2
def semidev (x : Lottery) := (max (mean x-x.low) 0 + max (mean x-x.high) 0)/2
def score (k : ℝ) (x : Lottery) := mean x - k*semidev x

theorem semidev_formula (x : Lottery) : semidev x = (x.high-x.low)/4 := by
  unfold semidev mean
  rw [max_eq_left (by linarith [x.ordered]), max_eq_right (by linarith [x.ordered])]
  ring

theorem monotone_sharp (k : ℝ) (hk : 0 ≤ k) :
    (∀ x y : Lottery, x.low ≤ y.low → x.high ≤ y.high → score k x ≤ score k y) ↔ k ≤ 2 := by
  constructor
  · intro h
    let x : Lottery := ⟨0,0,by norm_num⟩
    let y : Lottery := ⟨0,1,by norm_num⟩
    have hh := h x y (by norm_num [x,y]) (by norm_num [x,y])
    simp only [score, semidev_formula, mean, x, y] at hh
    linarith
  · intro h x y hl hh
    simp only [score, semidev_formula, mean]
    have h1 := mul_nonneg (show 0 ≤ 2+k by linarith) (sub_nonneg.mpr hl)
    have h2 := mul_nonneg (show 0 ≤ 2-k by linarith) (sub_nonneg.mpr hh)
    nlinarith

def model : Lottery := ⟨1,5,by norm_num⟩
theorem model_score : score 1 model = 2 := by
  norm_num [score, semidev_formula, mean, model]

#print axioms semidev_formula
#print axioms monotone_sharp
#print axioms model_score
end
end LeanMathProofs.Range1201_1250.N1210

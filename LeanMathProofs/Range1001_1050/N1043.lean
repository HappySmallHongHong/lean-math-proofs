import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! A.B. Atkinson, On the Measurement of Inequality (1970),
https://inequality.stanford.edu/sites/default/files/media/_media/pdf/Classic_Media/Atkinson_1970_Measurement%20and%20Methodology.pdf
§2: equally distributed equivalent income and normalized welfare loss.
Two positive-income individuals with strictly increasing midpoint-concave utility. -/
noncomputable section
namespace LeanMathProofs.Range1001_1050.N1043
structure Welfare where
  u : ℝ → ℝ
  increase : ∀ x y, 0<x → x<y → u x<u y
  concave : ∀ x y, 0<x → 0<y → (u x+u y)/2 ≤ u ((x+y)/2)

def EDE (W : Welfare) (a b e : ℝ) : Prop :=
  0<a ∧ 0<b ∧ 0<e ∧ 2*W.u e=W.u a+W.u b

def index (a b e : ℝ) := 1-e/((a+b)/2)

theorem uniqueEDE (W : Welfare) {a b e f : ℝ}
    (h : EDE W a b e) (k : EDE W a b f) : e=f := by
  rcases h with ⟨ha,hb,he,h⟩
  rcases k with ⟨_,_,hf,k⟩
  rcases lt_trichotomy e f with hl|hl|hl
  · linarith [W.increase e f he hl]
  · exact hl
  · linarith [W.increase f e hf hl]

theorem nonnegativeIndex (W : Welfare) {a b e : ℝ} (h : EDE W a b e) :
    0 ≤ index a b e ∧ index a b e < 1 := by
  rcases h with ⟨ha,hb,he,h⟩
  have hm : 0<(a+b)/2 := by linarith
  have hle : e≤(a+b)/2 := by
    by_contra! hn
    linarith [W.concave a b ha hb,W.increase ((a+b)/2) e hm hn]
  unfold index
  have h1 := (div_le_one hm).2 hle
  have h2 := div_pos he hm
  constructor <;> linarith

def linear : Welfare where
  u := id
  increase := by intros; assumption
  concave := by intros; rfl

theorem linearModel : EDE linear 1 3 2 := by norm_num [EDE,linear]

/-- For the source isoelastic utility ε=2, a harmonic equivalent income.
The explicit inverse-utility equation is verified on the positive domain. -/
theorem harmonicEquivalent (a b : ℝ) (ha:0<a) (hb:0<b) :
    2 / (2*a*b/(a+b)) = 1/a+1/b := by
  have hab : a+b≠0 := by positivity
  field_simp
  ring
#print axioms uniqueEDE
#print axioms nonnegativeIndex
#print axioms linear
#print axioms linearModel
#print axioms harmonicEquivalent
end LeanMathProofs.Range1001_1050.N1043

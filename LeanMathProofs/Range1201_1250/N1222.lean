import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Two-player restriction of *The Weighted Surplus Division Value for Cooperative
Games*, Symmetry 11(9), 1169 (2019), equal disweighted complaint.
The game has empty-coalition value zero; a,b are stand-alone payoffs and v the
grand coalition. Positive weights sum to one. -/
namespace LeanMathProofs.Range1201_1250.N1222
noncomputable section
structure Game where
  a : ℝ
  b : ℝ
  v : ℝ
  w : ℝ
  positive : 0 < w
  belowOne : w < 1

def Fair (g : Game) (x y : ℝ) : Prop :=
  x + y = g.v ∧ (g.a - x) / g.w = (g.b - y) / (1 - g.w)

def surplus (g : Game) : ℝ := g.v - g.a - g.b

theorem fair_iff (g : Game) (x y : ℝ) :
    Fair g x y ↔ x = g.a + g.w * surplus g ∧ y = g.b + (1-g.w)*surplus g := by
  have hw : g.w ≠ 0 := ne_of_gt g.positive
  have hz : 1 - g.w ≠ 0 := ne_of_gt (by linarith [g.belowOne])
  constructor
  · rintro ⟨h, he⟩
    have hc := (div_eq_div_iff hw hz).mp he
    constructor <;> unfold surplus <;> nlinarith [congrArg (fun z => g.w*z) h]
  · rintro ⟨rfl, rfl⟩
    constructor
    · unfold surplus
      ring
    · apply (div_eq_div_iff hw hz).mpr
      ring

theorem unique_fair (g : Game) : ∃! z : ℝ × ℝ, Fair g z.1 z.2 := by
  refine ⟨(g.a + g.w * surplus g, g.b + (1-g.w)*surplus g), ?_, ?_⟩
  · exact (fair_iff g _ _).mpr ⟨rfl,rfl⟩
  · intro z hz
    exact Prod.ext ((fair_iff g _ _).mp hz).1 ((fair_iff g _ _).mp hz).2

def model : Game := ⟨2,3,9,1/4,by norm_num,by norm_num⟩
theorem model_nontrivial : Fair model 3 6 := by
  norm_num [Fair, model]

#print axioms fair_iff
#print axioms unique_fair
#print axioms model_nontrivial
end
end LeanMathProofs.Range1201_1250.N1222

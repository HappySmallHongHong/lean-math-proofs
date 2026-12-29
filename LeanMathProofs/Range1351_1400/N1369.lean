import Mathlib.Tactic
/-! Getis and Ord (1992), General G spatial association statistic.
Three-vertex path, positive observations and symmetric binary weights,
diagonal omitted: (xy+yz)/(xy+yz+xz). -/
namespace LeanMathProofs.Range1351_1400.N1369
noncomputable def generalG (x y z : ℝ) := y*(x+z)/(y*(x+z)+x*z)

theorem exact_complement {x y z : ℝ} (hx : 0<x) (hy : 0<y) (hz : 0<z) :
    1-generalG x y z=x*z/(y*(x+z)+x*z) := by
  have h : 0<y*(x+z)+x*z := by positivity
  unfold generalG
  field_simp

theorem range {x y z : ℝ} (hx : 0<x) (hy : 0<y) (hz : 0<z) :
    0<generalG x y z ∧ generalG x y z<1 := by
  have h := exact_complement hx hy hz
  have h' : 0<x*z/(y*(x+z)+x*z) := by positivity
  constructor
  · unfold generalG; positivity
  · linarith

theorem middle_increases {x y₁ y₂ z : ℝ} (hx : 0<x) (hy : 0<y₁) (hz : 0<z)
    (h : y₁<y₂) : generalG x y₁ z<generalG x y₂ z := by
  have hy₂ : 0<y₂ := lt_trans hy h
  have hp : 0<x+z := by positivity
  have h₁ : 0<y₁*(x+z)+x*z := by positivity
  have h₂ : 0<y₂*(x+z)+x*z := by positivity
  unfold generalG
  apply (div_lt_div_iff₀ h₁ h₂).2
  nlinarith only [mul_pos (mul_pos (mul_pos (sub_pos.mpr h) hp) hx) hz]

theorem witness : generalG 1 1 1=2/3 ∧ generalG 1 2 1=4/5 := by norm_num [generalG]
#print axioms exact_complement
#print axioms range
#print axioms middle_increases
#print axioms witness
end LeanMathProofs.Range1351_1400.N1369

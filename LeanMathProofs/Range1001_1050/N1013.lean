import Mathlib.Tactic
/-! Andy Liu, Heaven and Earth, Mathematics Competitions 25(2) (2012),
Earthly 8, p10. https://www.wfnmc.org/Journal%202012%202.pdf#page=14
Counts of red, white, green, black balls drawn without replacement. -/
namespace LeanMathProofs.Range1001_1050.N1013
def Valid (r w g b : ℕ) : Prop := r≤6 ∧ w≤3 ∧ g≤2 ∧ b≤1
def Three (r w g b : ℕ) : Prop :=
  (0<r ∧ 0<w ∧ 0<g) ∨ (0<r ∧ 0<w ∧ 0<b) ∨
  (0<r ∧ 0<g ∧ 0<b) ∨ (0<w ∧ 0<g ∧ 0<b)
theorem guarantee (r w g b : ℕ) (h : Valid r w g b) (hs : 10≤r+w+g+b) :
    Three r w g b := by
  unfold Valid at h
  unfold Three
  omega
theorem sharp : Valid 6 3 0 0 ∧ 6+3+0+0=9 ∧ ¬ Three 6 3 0 0 := by unfold Valid Three; decide
#print axioms guarantee
#print axioms sharp
end LeanMathProofs.Range1001_1050.N1013

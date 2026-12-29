import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
/-! CEMC Fryer 2021 Q2(c). Coordinate distance via nonnegative square roots;
trips to homes and then the midpoint at constant speeds. -/
namespace LeanMathProofs.Range0801_0850.N0836
theorem distances (f g : ℝ) (hf:0≤f) (hg:0≤g)
    (hfs:f^2=240^2+100^2) (hgs:g^2=240^2+180^2) :
    f=260 ∧ g=300 := by
  constructor <;> nlinarith [sq_nonneg (f-260),sq_nonneg (g-300)]
theorem answer (speed : ℝ) (hs : 0<speed) :
    (∃ f g : ℝ, 0≤f ∧ 0≤g ∧ f^2=240^2+100^2 ∧
       g^2=240^2+180^2 ∧ (f+40)/80=(g+40)/speed) ↔ speed=272/3 := by
  constructor
  · rintro ⟨f,g,hf,hg,hfs,hgs,ht⟩
    obtain ⟨rfl,rfl⟩ := distances f g hf hg hfs hgs
    field_simp [ne_of_gt hs] at ht
    linarith
  · rintro rfl
    exact ⟨260,300,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
#print axioms distances
#print axioms answer
end LeanMathProofs.Range0801_0850.N0836

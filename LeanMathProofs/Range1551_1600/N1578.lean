import Mathlib
namespace LeanMathProofs.Range1551_1600.N1578
def menu (u₁ u₂ v₁ v₂ : ℝ) := max (u₁+v₁) (u₂+v₂)-max v₁ v₂
theorem utilityBounds (u₁ u₂ v₁ v₂ : ℝ) :
    min u₁ u₂ ≤ menu u₁ u₂ v₁ v₂ ∧ menu u₁ u₂ v₁ v₂ ≤ max u₁ u₂ := by
  unfold menu
  constructor
  · rcases le_total v₁ v₂ with h|h
    · rw [max_eq_right h]; linarith [min_le_right u₁ u₂, le_max_right (u₁+v₁) (u₂+v₂)]
    · rw [max_eq_left h]; linarith [min_le_left u₁ u₂, le_max_left (u₁+v₁) (u₂+v₂)]
  · apply (sub_le_iff_le_add).mpr
    apply max_le
    · linarith [le_max_left u₁ u₂, le_max_left v₁ v₂]
    · linarith [le_max_right u₁ u₂, le_max_right v₁ v₂]
theorem temptationAligned (u₁ u₂ v₁ v₂ : ℝ) (hu : u₂≤u₁) (hv : v₂≤v₁) :
    menu u₁ u₂ v₁ v₂=u₁ := by
  unfold menu
  rw [max_eq_left (by linarith : u₂+v₂≤u₁+v₁),max_eq_left hv]
  ring
theorem temptationCost (u₁ u₂ v₁ v₂ : ℝ) (hv : v₁≤v₂) :
    menu u₁ u₂ v₁ v₂=max (u₁-(v₂-v₁)) u₂ := by
  unfold menu
  rw [max_eq_right hv]
  rcases le_total (u₁+v₁) (u₂+v₂) with h|h
  · rw [max_eq_right h, max_eq_right (by linarith : u₁-(v₂-v₁)≤u₂)]; ring
  · rw [max_eq_left h, max_eq_left (by linarith : u₂≤u₁-(v₂-v₁))]; ring
theorem strictTemptationContrast : menu 4 1 0 2=2 ∧ menu 4 1 0 4=1 := by norm_num [menu]
#print axioms utilityBounds
#print axioms temptationAligned
#print axioms temptationCost
#print axioms strictTemptationContrast
end LeanMathProofs.Range1551_1600.N1578

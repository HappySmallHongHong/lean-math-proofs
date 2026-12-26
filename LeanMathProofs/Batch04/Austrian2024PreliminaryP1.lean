import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Lean60.Batch04.Austrian2024PreliminaryP1
theorem austrian2024_preliminary_p1 (a b : ℝ) (hb : b≠0) (f : ℝ→ℝ) :
    (∀ x y, f (a*f x+f y)=b*x+f y) ↔
      a=b ∧ ∃ c : ℝ, (1+a)*c=0 ∧ ∀ x, f x=x+c := by
  constructor
  · intro h
    have hi : Function.Injective f := by
      intro u v huv
      have hu := h u 0
      have hv := h v 0
      rw [huv] at hu
      have he : b*(u-v)=0 := by nlinarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hb)
    let c := -(a*f 0)
    have hf (y : ℝ) : f y=y+c := by
      have he := h 0 y
      simp only [mul_zero,zero_add] at he
      have he' := hi he
      dsimp [c]
      linarith
    have h0 := h 0 0
    have h1 := h 1 0
    simp only [hf] at h0 h1
    have hab : a=b := by nlinarith
    exact ⟨hab,c,by nlinarith,hf⟩
  · rintro ⟨rfl,c,hc,hf⟩ x y
    simp only [hf]
    nlinarith
#print axioms austrian2024_preliminary_p1
end Lean60.Batch04.Austrian2024PreliminaryP1

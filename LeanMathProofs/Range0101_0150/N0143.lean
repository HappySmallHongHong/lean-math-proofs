import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
namespace LeanMathProofs.Range0101_0150.N0143
theorem austrian2026_final_p4 (a : ℝ) :
    (∃ f : ℝ → ℝ, ∀ x y, f (f x+y)=a*x+f (x+f (f y))) ↔ a=0∨a=2 := by
  constructor
  · rintro ⟨f,h⟩
    by_cases ha : a=0
    · exact Or.inl ha
    · right
      have hs : Function.Surjective f := by
        intro z
        let x := (f 0-z)/a
        have hx := h x (-f x)
        rw [add_neg_cancel] at hx
        refine ⟨x+f (f (-f x)),?_⟩
        have hx' : a*x=f 0-z := by dsimp [x]; field_simp
        linarith
      obtain ⟨b,hb⟩ := hs 0
      have he (z : ℝ) : z=a*b+f (b+f z) := by
        obtain ⟨y,rfl⟩ := hs z
        simpa [hb] using h b y
      have hi : Function.Injective f := by
        intro u v h'
        have hu := he u
        have hv := he v
        rw [h'] at hu
        linarith
      have h2 (y : ℝ) : f (f y)=f 0+y := by
        have hh := h 0 y
        simp only [mul_zero,zero_add] at hh
        exact (hi hh).symm
      have h0 : f 0=0 := by
        have hh := h2 0
        simp only [add_zero] at hh
        exact hi hh
      have hf (x : ℝ) : f x=(1-a)*x := by
        have hh := h x 0
        rw [add_zero,h0,h0,add_zero,h2,h0,zero_add] at hh
        linarith
      have hh := h 1 0
      simp only [hf] at hh
      have hp : a*(a-2)=0 := by nlinarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left ha)
  · rintro (rfl|rfl)
    · exact ⟨fun _ => 0,by intro x y; simp⟩
    · exact ⟨fun x => -x,by intro x y; dsimp; ring⟩
#print axioms austrian2026_final_p4
end LeanMathProofs.Range0101_0150.N0143

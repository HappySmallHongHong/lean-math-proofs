import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Tactic
/- Marinescu, Monea, Stroe DOI10.7153/mia-18-107,
   Thm2 equivalence (a) ↔ (b), Eq(3.12), p1382. -/
namespace MarinescuWrightInnerCharacterization
def Wright (f : ℝ→ℝ) : Prop :=
  ∀ a b c d : ℝ,0≤a→a≤b→a≤c→b≤d→c≤d→a+d=b+c→f b+f c≤f a+f d
theorem solution (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] :
    Nonempty (InnerProductSpace 𝕜 E) ↔
      ∀ f,Wright f→∀ x y : E,
        f (‖x+y‖^2)+f (‖x-y‖^2)≤f ((‖x‖+‖y‖)^2)+f ((‖x‖-‖y‖)^2) := by
  constructor
  · rintro ⟨innerP⟩ f hf x y
    letI := innerP
    have H0 := parallelogram_law_with_norm 𝕜 x y
    have Hsum : (‖x‖-‖y‖)^2+(‖x‖+‖y‖)^2=‖x+y‖^2+‖x-y‖^2 := by nlinarith
    have hab : (‖x‖-‖y‖)^2≤‖x+y‖^2 := by
      have H := abs_norm_sub_norm_le x (-y)
      rw [norm_neg,sub_neg_eq_add] at H
      exact (sq_abs (‖x‖-‖y‖)).ge.trans (pow_le_pow_left₀ (abs_nonneg _) H 2)
    have hac : (‖x‖-‖y‖)^2≤‖x-y‖^2 := by
      have H := abs_norm_sub_norm_le x y
      exact (sq_abs (‖x‖-‖y‖)).ge.trans (pow_le_pow_left₀ (abs_nonneg _) H 2)
    have hbd : ‖x+y‖^2≤(‖x‖+‖y‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    have hcd : ‖x-y‖^2≤(‖x‖+‖y‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
    linarith [hf _ _ _ _ (sq_nonneg _) hab hac hbd hcd Hsum]
  · intro H
    have hId : Wright id := by intro a b c d _ _ _ _ _ h; simpa using h.ge
    have hle (x y : E) : ‖x+y‖^2+‖x-y‖^2≤2*(‖x‖^2+‖y‖^2) := by
      have HH := H id hId x y
      dsimp at HH; nlinarith
    have hEq (x y : E) : ‖x+y‖ * ‖x+y‖ + ‖x-y‖ * ‖x-y‖ = 2*(‖x‖*‖x‖+‖y‖*‖y‖) := by
      have H1 := hle x y
      have H2 := hle (x+y) (x-y)
      have he1 : (x+y)+(x-y)=(2:𝕜) • x := by module
      have he2 : (x+y)-(x-y)=(2:𝕜) • y := by module
      rw [he1,he2,norm_smul,norm_smul,RCLike.norm_two] at H2
      nlinarith
    exact ⟨InnerProductSpace.ofNorm 𝕜 hEq⟩
#print axioms solution
end MarinescuWrightInnerCharacterization

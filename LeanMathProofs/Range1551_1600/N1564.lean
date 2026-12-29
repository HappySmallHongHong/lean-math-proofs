import Mathlib
namespace LeanMathProofs.Range1551_1600.N1564

def variance (a b c w : ℝ) := w^2*a+(1-w)^2*b+2*w*(1-w)*c

theorem varianceGap (a b c w : ℝ) (h : a+b-2*c ≠ 0) :
    variance a b c w - (a*b-c^2)/(a+b-2*c) =
      (a+b-2*c)*(w-(b-c)/(a+b-2*c))^2 := by
  unfold variance
  field_simp
  ring

theorem uniqueMinimizer (a b c w : ℝ) (h : 0 < a+b-2*c) :
    variance a b c ((b-c)/(a+b-2*c)) ≤ variance a b c w ∧
    (variance a b c ((b-c)/(a+b-2*c)) = variance a b c w ↔
      w = (b-c)/(a+b-2*c)) := by
  have h1 := varianceGap a b c w (ne_of_gt h)
  have h2 := varianceGap a b c ((b-c)/(a+b-2*c)) (ne_of_gt h)
  rw [sub_self, zero_pow (by decide : (2:ℕ) ≠ 0), mul_zero, sub_eq_zero] at h2
  rw [h2]
  constructor
  · nlinarith [mul_nonneg h.le (sq_nonneg (w-(b-c)/(a+b-2*c)))]
  · constructor
    · intro he
      have hz : (a+b-2*c)*(w-(b-c)/(a+b-2*c))^2 = 0 := by linarith
      rcases mul_eq_zero.mp hz with hz|hz
      · exact False.elim ((ne_of_gt h) hz)
      · have := sq_eq_zero_iff.mp hz
        linarith
    · intro he
      rw [he, h2]
#print axioms varianceGap
#print axioms uniqueMinimizer
end LeanMathProofs.Range1551_1600.N1564

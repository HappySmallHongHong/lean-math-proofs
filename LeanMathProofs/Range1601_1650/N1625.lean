import Mathlib
noncomputable section
namespace LeanMathProofs.Range1601_1650.N1625

def russellRao (a b c d : ℝ) := a/(a+b+c+d)
def jaccard (a b c : ℝ) := a/(a+b+c)
theorem absence_gap (a b c d : ℝ) (h : 0 < a+b+c) (hn : 0 < a+b+c+d) :
    jaccard a b c-russellRao a b c d = a*d/((a+b+c)*(a+b+c+d)) := by
  unfold jaccard russellRao
  field_simp [ne_of_gt h,ne_of_gt hn]
  ring
theorem comparison (a b c d : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    russellRao a b c d ≤ jaccard a b c ∧
    (russellRao a b c d = jaccard a b c ↔ d=0) := by
  have h : 0 < a+b+c := by linarith
  have hn : 0 < a+b+c+d := by linarith
  have hgap := absence_gap a b c d h hn
  constructor
  · have hp : 0 ≤ a*d/((a+b+c)*(a+b+c+d)) := by positivity
    linarith
  · constructor
    · intro he
      have hz : a*d/((a+b+c)*(a+b+c+d))=0 := by linarith
      rcases (div_eq_zero_iff.mp hz) with hh|hh
      · rcases mul_eq_zero.mp hh with hh|hh
        · exact (ne_of_gt ha hh).elim
        · exact hh
      · exact (mul_ne_zero (ne_of_gt h) (ne_of_gt hn) hh).elim
    · intro hd0; subst d; simp [russellRao,jaccard]
#print axioms absence_gap
#print axioms comparison
end LeanMathProofs.Range1601_1650.N1625

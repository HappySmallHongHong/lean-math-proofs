import Mathlib
noncomputable section
namespace LeanMathProofs.Range1601_1650.N1627

def forbes (a b c d : ℝ) := a*(a+b+c+d)/((a+b)*(a+c))
theorem independence_gap (a b c d : ℝ) (hp : 0 < a+b) (hq : 0 < a+c) :
    forbes a b c d-1=(a*d-b*c)/((a+b)*(a+c)) := by
  unfold forbes
  field_simp [ne_of_gt hp,ne_of_gt hq]
  ring
theorem positive_association (a b c d : ℝ) (hp : 0 < a+b) (hq : 0 < a+c) :
    1 < forbes a b c d ↔ b*c < a*d := by
  have hg := independence_gap a b c d hp hq
  have hd : 0 < (a+b)*(a+c) := mul_pos hp hq
  constructor
  · intro h
    have hh : 0 < (a*d-b*c)/((a+b)*(a+c)) := by linarith
    have h' := (lt_div_iff₀ hd).1 hh
    linarith
  · intro h
    have hh : 0 < (a*d-b*c)/((a+b)*(a+c)) := div_pos (sub_pos.2 h) hd
    linarith
#print axioms independence_gap
#print axioms positive_association
end LeanMathProofs.Range1601_1650.N1627

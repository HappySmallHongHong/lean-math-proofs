import Mathlib.Tactic
/-! COMC 2016 C1 (a,b,c) pp.7–8:
https://cms.math.ca/wp-content/uploads/2024/06/comc2016-official-solutions-en.pdf#page=7
Magnitude d2 is nonnegative, not necessarily strictly positive if already AP. -/
namespace LeanMathProofs.Range0851_0900.N0875
def AP (a b c : ℝ) : Prop := b-a=c-b
noncomputable def d1 (a b c : ℝ) : ℝ := |(a+c)/2-b|
def d2 (a b c : ℝ) : ℝ := |2*b-a-c|
theorem repairs (a b c : ℝ) (b' c' : ℝ) (h1 : AP a b' c) (h2 : AP a b c') :
    |b'-b|=d1 a b c ∧ |c'-c|=d2 a b c := by
  dsimp [AP] at h1 h2
  have hb : b'=(a+c)/2 := by linarith
  have hc : c'=2*b-a := by linarith
  simp [d1,d2,hb,hc]
theorem part_a (b : ℝ) : AP 2 b 8 ↔ b=5 := by unfold AP; constructor <;> intro h <;> linarith
theorem part_b : d1 1 13 17=4 ∧ d2 1 13 17=8 := by norm_num [d1,d2]
theorem part_c (a b c : ℝ) : 2*d1 a b c=d2 a b c := by
  unfold d1 d2
  rw [show 2*b-a-c=-(2*((a+c)/2-b)) by ring,abs_neg,abs_mul]
  norm_num
theorem alreadyAP : AP 1 2 3 ∧ d1 1 2 3 = 0 ∧ d2 1 2 3 = 0 := by
  norm_num [AP,d1,d2]
#print axioms alreadyAP
#print axioms repairs
#print axioms part_a
#print axioms part_b
#print axioms part_c
end LeanMathProofs.Range0851_0900.N0875

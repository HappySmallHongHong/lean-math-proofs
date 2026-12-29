import Mathlib
noncomputable section
namespace LeanMathProofs.Range1601_1650.N1630

def sokalSneath (a b c : ℝ) := a/(a+2*(b+c))
def jaccard (a b c : ℝ) := a/(a+b+c)
theorem relation_to_jaccard (a b c : ℝ) (hp : 0 < a+b+c) (hq : 0 < a+2*(b+c)) :
    sokalSneath a b c = jaccard a b c/(2-jaccard a b c) := by
  unfold sokalSneath jaccard
  rw [show 2-a/(a+b+c)=(a+2*(b+c))/(a+b+c) by field_simp [ne_of_gt hp]; ring]
  field_simp [ne_of_gt hp,ne_of_gt hq]
theorem mismatch_penalty (a b c : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    sokalSneath a b c ≤ jaccard a b c ∧
    (sokalSneath a b c=jaccard a b c ↔ b=0 ∧ c=0) := by
  have hp : 0 < a+b+c := by linarith
  have hq : 0 < a+2*(b+c) := by linarith
  unfold sokalSneath jaccard
  constructor
  · apply (div_le_div_iff₀ hq hp).2; nlinarith [mul_nonneg (le_of_lt ha) hb,mul_nonneg (le_of_lt ha) hc]
  · rw [div_eq_div_iff (ne_of_gt hq) (ne_of_gt hp)]
    constructor
    · intro h
      have h' : a*(b+c)=0 := by nlinarith only [h]
      rcases mul_eq_zero.mp h' with h'|h'
      · exact (ne_of_gt ha h').elim
      · constructor <;> linarith
    · rintro ⟨rfl,rfl⟩; ring
def lossTransform (x : ℝ) := 2*x/(1+x)
theorem loss_relation (a b c : ℝ) (hp : 0<a+b+c) (hq : 0<a+2*(b+c)) :
    1-sokalSneath a b c = lossTransform (1-jaccard a b c) := by
  unfold sokalSneath jaccard lossTransform
  rw [show 1-a/(a+b+c)=(b+c)/(a+b+c) by field_simp [ne_of_gt hp]; ring]
  rw [show 1+(b+c)/(a+b+c)=(a+2*(b+c))/(a+b+c) by field_simp [ne_of_gt hp]; ring]
  field_simp [ne_of_gt hp,ne_of_gt hq]
theorem loss_monotone (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    lossTransform x ≤ lossTransform y := by
  have hd1 : 0 < 1+x := by linarith
  have hd2 : 0 < 1+y := by linarith
  unfold lossTransform
  apply (div_le_div_iff₀ hd1 hd2).2
  nlinarith only [hxy]
theorem loss_subadditive (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    lossTransform (x+y) ≤ lossTransform x+lossTransform y := by
  have hd1 : 0<1+x := by linarith
  have hd2 : 0<1+y := by linarith
  have hd3 : 0<1+x+y := by linarith
  have h1 : 2*x/(1+x+y) ≤ 2*x/(1+x) := (div_le_div_iff₀ hd3 hd1).2 (by nlinarith [mul_nonneg hx hy])
  have h2 : 2*y/(1+x+y) ≤ 2*y/(1+y) := (div_le_div_iff₀ hd3 hd2).2 (by nlinarith [mul_nonneg hx hy])
  unfold lossTransform
  rw [show 2*(x+y)/(1+(x+y))=2*x/(1+x+y)+2*y/(1+x+y) by ring]
  linarith
theorem triangle_transfer (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : x ≤ y+z) : lossTransform x ≤ lossTransform y+lossTransform z :=
  le_trans (loss_monotone x (y+z) hx h) (loss_subadditive y z hy hz)
#print axioms loss_relation
#print axioms loss_monotone
#print axioms loss_subadditive
#print axioms triangle_transfer
#print axioms relation_to_jaccard
#print axioms mismatch_penalty
end LeanMathProofs.Range1601_1650.N1630

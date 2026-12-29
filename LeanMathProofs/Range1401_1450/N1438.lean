import Mathlib

open scoped BigOperators

noncomputable section

namespace LeanMathProofs.Range1401_1450.N1438

def loss (t x m : ℝ) : ℝ := if m ≤ x then t*(x-m)^2 else (1-t)*(x-m)^2
def empirical (t x y m : ℝ) : ℝ := loss t x m + loss t y m

 theorem strict_minimum_inside (t x y m : ℝ) (ht : 0 < t) (ht1 : t < 1) (hxy : x < y) (hmx : x ≤ m) (hmy : m ≤ y) : empirical t x y m - empirical t x y ((1-t)*x+t*y) = (m-((1-t)*x+t*y))^2 := by
  have hlo : x < (1-t)*x+t*y := by nlinarith [mul_pos ht (sub_pos.mpr hxy)]
  have hhi : (1-t)*x+t*y ≤ y := by nlinarith [mul_pos (sub_pos.mpr ht1) (sub_pos.mpr hxy)]
  unfold empirical loss
  rcases eq_or_lt_of_le hmx with he | he
  · subst m
    rw [if_pos (le_refl x), if_pos (le_of_lt hxy), if_neg (not_le.mpr hlo), if_pos hhi]
    ring
  · rw [if_neg (not_le.mpr he), if_pos hmy, if_neg (not_le.mpr hlo), if_pos hhi]
    ring

 theorem nondegenerate_quarter : empirical (1/4) 0 4 1 < empirical (1/4) 0 4 2 := by
  norm_num [empirical, loss]

theorem global_unique_expectile (t x y m : ℝ) (ht : 0 < t) (ht1 : t < 1)
    (hxy : x < y) :
    empirical t x y ((1-t)*x+t*y) ≤ empirical t x y m ∧
    (empirical t x y ((1-t)*x+t*y)=empirical t x y m ↔ m=(1-t)*x+t*y) := by
  have hlo : x < (1-t)*x+t*y := by nlinarith [mul_pos ht (sub_pos.mpr hxy)]
  have hhi : (1-t)*x+t*y < y := by nlinarith [mul_pos (sub_pos.mpr ht1) (sub_pos.mpr hxy)]
  have hgap : ∀ z, z≠(1-t)*x+t*y → empirical t x y ((1-t)*x+t*y) < empirical t x y z := by
    intro z hz
    by_cases hzx : z < x
    · have hdiff := strict_minimum_inside t x y x ht ht1 hxy (le_refl x) (le_of_lt hxy)
      have hxstrict : empirical t x y ((1-t)*x+t*y) < empirical t x y x := by
        nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_lt hlo))]
      have hzstrict : empirical t x y x < empirical t x y z := by
        unfold empirical loss
        rw [if_pos (le_refl x),if_pos (le_of_lt hxy),if_pos (le_of_lt hzx),if_pos (by linarith : z ≤ y)]
        have h1 : 0 < t*(x-z)^2 := mul_pos ht (sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_gt hzx)))
        have h2 : 0 < t*((y-z)^2-(y-x)^2) := by
          apply mul_pos ht
          nlinarith [mul_pos (sub_pos.mpr hzx) (by linarith : 0 < 2*y-x-z)]
        nlinarith only [h1,h2]
      exact lt_trans hxstrict hzstrict
    · by_cases hzy : y < z
      · have hdiff := strict_minimum_inside t x y y ht ht1 hxy (le_of_lt hxy) (le_refl y)
        have hystrict : empirical t x y ((1-t)*x+t*y) < empirical t x y y := by
          nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_gt hhi))]
        have hzstrict : empirical t x y y < empirical t x y z := by
          unfold empirical loss
          rw [if_neg (not_le.mpr hxy),if_pos (le_refl y),if_neg (by linarith : ¬ z ≤ x),if_neg (not_le.mpr hzy)]
          have h1 := mul_pos (sub_pos.mpr ht1) (sq_pos_of_ne_zero (sub_ne_zero.mpr (ne_of_lt hzy)))
          have h2 : 0 < (1-t)*((x-z)^2-(x-y)^2) := by
            apply mul_pos (sub_pos.mpr ht1)
            nlinarith [mul_pos (sub_pos.mpr hzy) (by linarith : 0 < z+y-2*x)]
          nlinarith only [h1,h2]
        exact lt_trans hystrict hzstrict
      · have hdiff := strict_minimum_inside t x y z ht ht1 hxy (le_of_not_gt hzx) (le_of_not_gt hzy)
        nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hz)]
  constructor
  · by_cases hm : m=(1-t)*x+t*y
    · rw [hm]
    · exact le_of_lt (hgap m hm)
  · constructor
    · intro he
      by_contra hm
      exact (ne_of_lt (hgap m hm)) he
    · intro hm
      rw [hm]

#print axioms global_unique_expectile
#print axioms strict_minimum_inside
#print axioms nondegenerate_quarter

end LeanMathProofs.Range1401_1450.N1438

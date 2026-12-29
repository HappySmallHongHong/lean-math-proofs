import Mathlib

open scoped BigOperators

noncomputable section

namespace LeanMathProofs.Range1401_1450.N1424

def probability (a n r : ℕ) : ℚ := (Nat.choose (a+n-r) n : ℚ)/(a:ℚ)^n

 theorem three_card_two_shuffle : probability 2 3 1 = 1/2 ∧ probability 2 3 2=1/8 ∧ probability 2 3 3=0 ∧ probability 2 3 1+4*probability 2 3 2+probability 2 3 3=1 := by
  norm_num [probability, Nat.choose]

 theorem three_card_four_shuffle : probability 4 3 1 = 5/16 ∧ probability 4 3 2=5/32 ∧ probability 4 3 3=1/16 ∧ probability 4 3 1+4*probability 4 3 2+probability 4 3 3=1 := by
  norm_num [probability, Nat.choose]

 theorem one_shuffle_not_uniform : probability 2 3 1 > 1/6 ∧ probability 2 3 3 < 1/6 := by
  norm_num [probability,Nat.choose]

theorem probability_antitone_rising (a n r s : ℕ) (h : r ≤ s) :
    probability a n s ≤ probability a n r := by
  unfold probability
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.choose_le_choose n (Nat.sub_le_sub_left h (a+n))

def tvThree (a : ℕ) : ℚ :=
  (|probability a 3 1-1/6|+4*|probability a 3 2-1/6|+|probability a 3 3-1/6|)/2

theorem exact_variation_improves : tvThree 2=1/3 ∧ tvThree 4=7/48 ∧ tvThree 4<tvThree 2 := by
  norm_num [tvThree,probability,Nat.choose,abs_of_nonneg,abs_of_nonpos]
#print axioms probability_antitone_rising
#print axioms exact_variation_improves
#print axioms three_card_two_shuffle
#print axioms three_card_four_shuffle
#print axioms one_shuffle_not_uniform

end LeanMathProofs.Range1401_1450.N1424

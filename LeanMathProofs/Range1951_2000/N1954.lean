import Mathlib

/- BandtPompeOrdinalEntropy — Bandt/Pompe2001 preprint published2002 §II ordinal patterns and entropy
Actual ordinal patterns of length-three windows in two finite permutations, strictly increasing and reversing order relations, positive vs zero Shannon entropy.
https://edocs.tib.eu/files/e01fn13/733610978.pdf -/
namespace LeanMathProofs.Range1951_2000.N1954
def pattern (a b c : ℤ) : Bool×Bool×Bool := (decide (a < b),decide (a < c),decide (b < c))
def windows (x : Fin 5 → ℤ) : List (Bool×Bool×Bool) :=
  [pattern (x 0) (x 1) (x 2),pattern (x 1) (x 2) (x 3),pattern (x 2) (x 3) (x 4)]
theorem actual_patterns :
    windows ![0,1,2,3,4]=[(true,true,true),(true,true,true),(true,true,true)] ∧
    windows ![0,2,1,4,3]=[(true,true,false),(false,true,true),(true,true,false)] := by decide
theorem monotone_invariance (f : ℤ → ℤ) (hf : StrictMono f) (a b c : ℤ) :
    pattern (f a) (f b) (f c)=pattern a b c := by
  simp [pattern,hf.lt_iff_lt]
theorem reversing (f : ℤ → ℤ) (hf : StrictAnti f) (a b c : ℤ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    pattern (f a) (f b) (f c)=(!(decide (a < b)),!(decide (a < c)),!(decide (b < c))) := by
  have helper (u v : ℤ) (h : u ≠ v) : decide (f u < f v)= !decide (u < v) := by
    rcases lt_or_gt_of_ne h with hl|hl
    · simp [hl,not_lt.mpr (hf hl).le]
    · simp [not_lt.mpr hl.le,hf hl]
  unfold pattern
  rw [helper a b hab,helper a c hac,helper b c hbc]
noncomputable def entropy (p : ℝ) := -(p*Real.log p+(1-p)*Real.log (1-p))/Real.log 2
theorem positive_entropy (p : ℝ) (hp : 0 < p) (hq : p < 1) : 0 < entropy p := by
  have h1 := Real.log_neg hp hq
  have h2 := Real.log_neg (show 0 < 1-p by linarith) (show 1-p < 1 by linarith)
  unfold entropy
  apply div_pos _ (Real.log_pos (by norm_num))
  nlinarith [mul_neg_of_pos_of_neg hp h1,mul_neg_of_pos_of_neg (show 0 < 1-p by linarith) h2]
theorem actual_entropy : entropy 1=0 ∧ 0 < entropy (2/3) := by
  constructor
  · norm_num [entropy]
  · exact positive_entropy _ (by norm_num) (by norm_num)
#print axioms reversing
#print axioms actual_patterns
#print axioms monotone_invariance
#print axioms positive_entropy
#print axioms actual_entropy
end LeanMathProofs.Range1951_2000.N1954

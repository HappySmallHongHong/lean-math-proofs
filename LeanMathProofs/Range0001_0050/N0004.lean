import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

noncomputable section

/-!
# Austrian Mathematical Olympiad 2025, National Competition, preliminary round, problem 1
Proposed by Karl Czakler.
Source: https://oemo.at/OeMO/solutions/ZWF/2025
The full strict inequality for arbitrary ordered, pairwise distinct non-negative inputs.
-/

namespace LeanMathProofs.Range0001_0050.N0004

private theorem two_variable_bound (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hne : A ≠ B) : 4 < (A+B)*(A/B^2 + B/A^2) := by
  have hsq : 0 < (A-B)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hfac : 0 < A^2 + 3*A*B + B^2 := by positivity
  have hp := mul_pos hsq hfac
  have hex : (A+B)*(A^3+B^3)-4*(A^2*B^2) =
      (A-B)^2*(A^2+3*A*B+B^2) := by ring
  rw [← hex] at hp
  have he : (A+B)*(A/B^2 + B/A^2) =
      ((A+B)*(A^3+B^3))/(A^2*B^2) := by
    field_simp [ne_of_gt hA, ne_of_gt hB]
    ring
  rw [he]
  apply (lt_div_iff₀ (show 0 < A^2*B^2 by positivity)).2
  linarith

private theorem min_last (a b c : ℝ) (hc : 0 ≤ c)
    (hca : c < a) (hcb : c < b) (hab : a ≠ b) :
    4 < (a+b+c)*(a/(b-c)^2 + b/(c-a)^2 + c/(a-b)^2) := by
  let A := a-c
  let B := b-c
  have hA : 0 < A := by dsimp [A]; linarith
  have hB : 0 < B := by dsimp [B]; linarith
  have hAB : A ≠ B := by
    intro h
    apply hab
    dsimp [A,B] at h
    linarith
  have ha : 0 ≤ a := by linarith
  have hb : 0 ≤ b := by linarith
  have hrat1 : A/B^2 ≤ a/(b-c)^2 := by
    change (a-c)/(b-c)^2 ≤ _
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  have hrat2 : B/A^2 ≤ b/(c-a)^2 := by
    rw [show (c-a)^2 = A^2 by dsimp [A]; ring]
    exact div_le_div_of_nonneg_right (show B ≤ b by dsimp [B]; linarith) (sq_nonneg _)
  have hsum : A/B^2 + B/A^2 ≤ a/(b-c)^2 + b/(c-a)^2 + c/(a-b)^2 := by
    linarith [div_nonneg hc (sq_nonneg (a-b))]
  have hfirst : A+B ≤ a+b+c := by dsimp [A,B]; linarith
  have hrat_pos : 0 ≤ A/B^2 + B/A^2 := by positivity
  have htotal_pos : 0 ≤ a+b+c := by positivity
  exact lt_of_lt_of_le (two_variable_bound A B hA hB hAB)
    (mul_le_mul hfirst hsum hrat_pos htotal_pos)

theorem solution (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    4 < (a+b+c)*(a/(b-c)^2 + b/(c-a)^2 + c/(a-b)^2) := by
  by_cases h1 : c < a
  · by_cases h2 : c < b
    · exact min_last a b c hc h1 h2 hab
    · have h3 : b < c := lt_of_le_of_ne (le_of_not_gt h2) hbc
      calc
        4 < (c+a+b)*(c/(a-b)^2 + a/(b-c)^2 + b/(c-a)^2) :=
          min_last c a b hb h3 (lt_trans h3 h1) hca
        _ = _ := by ring
  · have h3 : a < c := lt_of_le_of_ne (le_of_not_gt h1) hca.symm
    by_cases h2 : a < b
    · calc
        4 < (b+c+a)*(b/(c-a)^2 + c/(a-b)^2 + a/(b-c)^2) :=
          min_last b c a ha h2 h3 hbc
        _ = _ := by ring
    · have h4 : b < a := lt_of_le_of_ne (le_of_not_gt h2) hab.symm
      calc
        4 < (c+a+b)*(c/(a-b)^2 + a/(b-c)^2 + b/(c-a)^2) :=
          min_last c a b hb (lt_trans h4 h3) h4 hca
        _ = _ := by ring

#print axioms solution

end LeanMathProofs.Range0001_0050.N0004

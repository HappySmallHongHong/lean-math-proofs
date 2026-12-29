import Mathlib.Tactic

/-! Separate source-originated vacuity observation; not a correction of the
true official fixed-point theorem and not a new counted main module.
CMS COMC 2009 B3(c), exam p.4, official solutions p.14.
https://w7.cms.math.ca/Competitions/COMC/examarchive/comc2009-exam-en.pdf#page=4
https://w7.cms.math.ca/Competitions/COMC/examarchive/comc2009-official-solutions-en.pdf#page=14
-/
namespace LeanMathProofs.QualityAudit.Q0001

theorem no_models (p q : ℝ → ℝ)
    (comm : ∀ x, p (q x) = q (p x))
    (he : ∀ x, 2 * (q (p x))^4 + 2 = (p x)^4 + (p x)^3) : False := by
  let x : ℕ → ℝ := Nat.rec 0 (fun _ y => q y)
  let t : ℕ → ℝ := fun n => p (x n)
  have recEq (n : ℕ) : 2 * (t (n+1))^4 + 2 = (t n)^4 + (t n)^3 := by
    have hc : t (n+1) = q (t n) := comm (x n)
    rw [hc]
    exact he (x n)
  have cube_le_fourth (n : ℕ) : (t n)^3 ≤ (t n)^4 := by
    by_cases hneg : t n < 0
    · have hc : (t n)^3 ≤ 0 := by
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (t n)) (le_of_lt hneg)]
      nlinarith [hc, sq_nonneg ((t n)^2)]
    · have hn : 0 ≤ t n := le_of_not_gt hneg
      by_cases hlarge : 1 ≤ t n
      · nlinarith [mul_nonneg (pow_nonneg hn 3) (sub_nonneg.mpr hlarge)]
      · have hsmall : t n < 1 := lt_of_not_ge hlarge
        have hs : (t n)^2 < 1 := by
          nlinarith [mul_pos (sub_pos.mpr hsmall) (show 0 < t n + 1 by linarith)]
        have hc : (t n)^3 ≤ (t n)^2 := by
          nlinarith [mul_nonneg (sq_nonneg (t n)) (sub_nonneg.mpr (le_of_lt hsmall))]
        have hfour : (t n)^4 ≤ (t n)^2 := by
          nlinarith [mul_nonneg (sq_nonneg (t n)) (sub_nonneg.mpr (le_of_lt hs))]
        nlinarith [recEq n, sq_nonneg ((t (n+1))^2)]
  have step (n : ℕ) : (t (n+1))^4 + 1 ≤ (t n)^4 := by
    linarith [recEq n, cube_le_fourth n]
  have bound (n : ℕ) : (t n)^4 + (n : ℝ) ≤ (t 0)^4 := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Nat.cast_succ]
      linarith [step n]
  obtain ⟨n, hn⟩ := exists_nat_gt ((t 0)^4)
  nlinarith [bound n, sq_nonneg ((t n)^2)]

#print axioms no_models
end LeanMathProofs.QualityAudit.Q0001

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Canadian Open Mathematics Challenge 2000, A2
Source: https://www2.cms.math.ca/Competitions/COMC/examarchive/comc2000-exam-en.pdf#page=2

With zero-based indexing, the signed multiples of nine start with -9, 18,
-27, 36, and so on. Determine the number of terms whose sum is 180.
-/

set_option autoImplicit false

namespace LeanMathProofs.Range0001_0050.N0010

/-- Zero-based term of the alternating sequence. -/
def term (i : ℕ) : ℤ :=
  if i % 2 = 0 then -(9 * ((i : ℤ) + 1)) else 9 * ((i : ℤ) + 1)

/-- Sum of the first n terms. -/
def partialSum : ℕ → ℤ
  | 0 => 0
  | n + 1 => partialSum n + term n

theorem partialSum_eq_sum (n : ℕ) :
    partialSum n = ∑ i ∈ Finset.range n, term i := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
      rw [Finset.sum_range_succ]
      exact congrArg (fun z => z + term n) ih

lemma term_even (k : ℕ) : term (2*k) = -9 * (2*(k : ℤ) + 1) := by
  unfold term
  rw [if_pos (by omega)]
  push_cast
  ring

lemma term_odd (k : ℕ) : term (2*k+1) = 9 * (2*(k : ℤ) + 2) := by
  unfold term
  rw [if_neg (by omega)]
  push_cast
  ring

lemma partialSum_even (k : ℕ) : partialSum (2*k) = 9 * (k : ℤ) := by
  induction k with
  | zero => simp [partialSum]
  | succ k ih =>
      rw [show 2 * (k + 1) = (2*k+1)+1 by omega]
      change partialSum (2*k) + term (2*k) + term (2*k+1) =
        9 * ((k+1 : ℕ) : ℤ)
      rw [ih, term_even, term_odd]
      push_cast
      ring

lemma partialSum_odd (k : ℕ) : partialSum (2*k+1) = -9*((k : ℤ)+1) := by
  change partialSum (2*k) + term (2*k) = _
  rw [partialSum_even, term_even]
  ring

/-- The complete answer, including uniqueness among all nonnegative n. -/
theorem answer (n : ℕ) : partialSum n = 180 ↔ n = 40 := by
  constructor
  · intro h
    rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with h0 | h1
    · rw [show n = 2*(n/2) by omega, partialSum_even] at h
      omega
    · rw [show n = 2*(n/2)+1 by omega, partialSum_odd] at h
      omega
  · rintro rfl
    rw [show (40 : ℕ) = 2*20 by decide, partialSum_even]
    norm_num

#print axioms answer
#print axioms partialSum_eq_sum

end LeanMathProofs.Range0001_0050.N0010

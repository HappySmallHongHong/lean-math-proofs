import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Digits

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000
/-! HMMT Feb 2026, Algebra and Number Theory Round Q8.
    Primary problem: https://hmmt-archive.s3.amazonaws.com/tournaments/2026/feb/algnt/problems.pdf#page=1
    Official solution: https://hmmt-archive.s3.amazonaws.com/tournaments/2026/feb/algnt/solutions.pdf#page=6
    Original formalization of the mathematical target. -/
namespace LeanMathProofs.Range1701_1750.N1710

instance : Fact (Nat.Prime 397) := ⟨by decide⟩
theorem solution (a : ℕ → ZMod 397) (h0 : a 0=1)
    (hrec : ∀ n, a (n+1)*(a n+1)^2=a n)
    (hfinal : a 2026=9) : (∑ n ∈ Finset.range 2027, a n)=279 := by
  have hn : ∀ n, a n≠0 := by
    intro n
    induction n with
    | zero => rw [h0]; decide
    | succ n ih =>
      intro h
      specialize hrec n
      rw [h] at hrec
      simp at hrec
      exact ih hrec.symm
  have hstep : ∀ n, a n = (a (n+1))⁻¹ - (a n)⁻¹ - 2 := by
    intro n
    have h := hrec n
    have h2 : a (n+1) * (a n * (a n + 2) + 1) = a n := by linear_combination h
    field_simp [hn n, hn (n+1)]
    linear_combination h2
  have hs : ∀ k, (∑ n ∈ Finset.range k, a n) = (a k)⁻¹ - (a 0)⁻¹ - 2*(k : ZMod 397) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ,ih]
      have hk := hstep k
      push_cast
      linear_combination hk
  have hnext : a 2027 = (9 : ZMod 397)/100 := by
    specialize hrec 2026
    rw [hfinal] at hrec
    have hx : (100 : ZMod 397)≠0 := by decide
    apply (eq_div_iff hx).mpr
    exact hrec
  rw [hs,hnext,h0]
  norm_num
  have h9 : (9 : ZMod 397)≠0 := by decide
  field_simp [h9]
  norm_num
  decide
#print axioms solution

end LeanMathProofs.Range1701_1750.N1710

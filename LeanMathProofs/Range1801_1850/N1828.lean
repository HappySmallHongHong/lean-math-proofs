import Mathlib.Tactic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Digits
import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Defs

set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
/-! Official HMMT 2024-nov-thmQ2.
    Primary https://hmmt-archive.s3.amazonaws.com/tournaments/2024/nov/thm/problems.pdf#page=1
    Official solution https://hmmt-archive.s3.amazonaws.com/tournaments/2024/nov/thm/solutions.pdf#page=1
    Original mathematical formalization. -/
namespace LeanMathProofs.Range1801_1850.N1828
open BigOperators

def digitSum (n:ℕ) : ℕ := if n<100 then n%10+n/10 else (Nat.digits 10 n).sum
def good (n:ℕ) : Prop := 2≤n ∧ ∀ a:Fin n,0<a.val → 7≤digitSum a.val ∨ 7≤digitSum (n-a.val)
instance (n:ℕ) : Decidable (good n) := by unfold good; infer_instance
theorem two_digit (n:ℕ) (hn:n<100) : digitSum n=(Nat.digits 10 n).sum := by
  simp only [digitSum,if_pos hn]
  by_cases hz:n=0
  · subst n; simp [Nat.digits_zero]
  rw [Nat.digits_eq_cons_digits_div (by decide) hz]
  have hq:n/10<10:=by omega
  by_cases hzero:n/10=0
  · simp [hzero]
  · rw [Nat.digits_of_lt 10 (n/10) hzero hq]; simp
#print axioms two_digit
theorem witness : good 49 := by decide
theorem lower (n:ℕ) (h:good n) : 49≤n := by
  by_contra! hb
  have ex : ∀ n:Fin 49, ¬good n.val := by decide
  exact ex ⟨n,hb⟩ h
#print axioms witness
#print axioms lower

end LeanMathProofs.Range1801_1850.N1828

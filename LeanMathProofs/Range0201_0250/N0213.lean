import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open scoped BigOperators
namespace LeanMathProofs.Range0201_0250.N0213
private theorem telescoping (n k : ℕ) (hn : 0<n) :
    (∑ i ∈ Finset.range k, (2:ℚ)/((n+i:ℕ):ℚ)/((n+i+1:ℕ):ℚ)) =
      2/(n:ℚ)-2/((n+k:ℕ):ℚ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ,ih]
    have h1 : (n:ℚ)+k≠0 := by positivity
    have h2 : (n:ℚ)+k+1≠0 := by positivity
    push_cast
    field_simp
    ring
theorem bmo2025_r2_q1 (n : ℕ) (hn : 0<n) :
    ∃ k : ℕ, ∃ a : Fin k → ℕ, Function.Injective a ∧
      (∀ i, 0<a i) ∧
      (1:ℚ)/n=∑ i, 1/(((a i:ℚ)*((a i:ℚ)+1))/2) := by
  refine ⟨n,fun i => n+i.val,?_,?_,?_⟩
  · intro i j h; apply Fin.ext; dsimp at h; omega
  · intro i; dsimp; omega
  · have he := telescoping n n hn
    have hne : (n:ℚ)≠0 := by positivity
    have hs : (2:ℚ)/(n:ℚ)-2/((n+n:ℕ):ℚ)=1/(n:ℚ) := by
      push_cast; field_simp; ring
    rw [hs] at he
    rw [←he]
    rw [←Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    have h1 : (n:ℚ)+i.val≠0 := by positivity
    have h2 : (n:ℚ)+i.val+1≠0 := by positivity
    field_simp
#print axioms bmo2025_r2_q1
end LeanMathProofs.Range0201_0250.N0213

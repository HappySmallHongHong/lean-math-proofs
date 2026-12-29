import Mathlib
namespace LeanMathProofs.Range1651_1700.N1668
/- Bera, Paul and Subramanian, EJGTA 14(1) Theorem 3.1:
the second Zagreb index in a stepwise-irregular graph is even.
The edge-degree condition is explicit. -/
open Finset
theorem consecutive_degrees_product_even (a b : ℕ)
    (h : a+1=b ∨ b+1=a) : Even (a*b) := by
  rcases h with h|h
  · rw [← h]
    by_cases ha : a%2=0
    · exact (show Even a from ⟨a/2, by omega⟩).mul_right _
    · have h' : Even (a+1) := ⟨(a+1)/2, by omega⟩
      exact h'.mul_left _
  · rw [← h]
    by_cases hb : b%2=0
    · exact (show Even b from ⟨b/2, by omega⟩).mul_left _
    · exact (show Even (b+1) from ⟨(b+1)/2, by omega⟩).mul_right _

theorem zagreb_index_even {E : Type*} (S : Finset E) (a b : E → ℕ)
    (h : ∀ e ∈ S, a e+1=b e ∨ b e+1=a e) :
    Even (∑ e ∈ S, a e*b e) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert e S he ih =>
    rw [Finset.sum_insert he]
    exact (consecutive_degrees_product_even _ _ (h e (mem_insert_self _ _))).add
      (ih (fun x hx => h x (mem_insert_of_mem hx)))

#print axioms consecutive_degrees_product_even
#print axioms zagreb_index_even
end LeanMathProofs.Range1651_1700.N1668

import Mathlib
namespace LeanMathProofs.Range1651_1700.N1672
/- Eze and Jajcay, EJGTA 14(1), Lemma 3.2: a nonempty family of
vertices S and each member occurring in M Moore trees imply some
tree contains at least M|S|/|V| vertices. Explicit incidence model. -/
open Finset
variable {V : Type*} [Fintype V] [Nonempty V]
theorem moore_tree_average (R : V → V → Prop) [DecidableRel R]
    (S : Finset V) (M : ℕ)
    (hcard : ∀ v ∈ S, (univ.filter (fun u => R u v)).card=M) :
    ∃ u : V, M*S.card ≤ Fintype.card V*(S.filter (R u)).card := by
  classical
  have hsum : ∑ u : V, (S.filter (R u)).card = M*S.card := by
    simp only [card_eq_sum_ones, sum_filter]
    rw [sum_comm]
    have hcols : ∀ v ∈ S, ∑ u : V, (if R u v then 1 else 0) = M := by
      intro v hv
      rw [← sum_filter, ← card_eq_sum_ones]
      exact hcard v hv
    rw [sum_congr rfl hcols]
    simp [Nat.mul_comm]
  by_contra hn
  push_neg at hn
  have ht : (∑ u : V, Fintype.card V*(S.filter (R u)).card) <
      ∑ _u : V, M*S.card := by
    apply sum_lt_sum
    · exact fun u _ => Nat.le_of_lt (hn u)
    · obtain ⟨u⟩ := ‹Nonempty V›
      exact ⟨u,mem_univ _,hn u⟩
  rw [← mul_sum, hsum] at ht
  simp [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] at ht

#print axioms moore_tree_average
end LeanMathProofs.Range1651_1700.N1672

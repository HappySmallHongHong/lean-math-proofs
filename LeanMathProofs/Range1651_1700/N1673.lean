import Mathlib
namespace LeanMathProofs.Range1651_1700.N1673
/- Basak, Doem and Nahak, EJGTA 14(1), Proposition 3.3; two
distinct codimension-one faces in one maximal simplex intersect in
codimension two. The subsequent triangle-free link property is explicit. -/
open Finset
theorem ridge_intersection_card {V : Type*} [DecidableEq V]
    (A B C : Finset V) (d : ℕ)
    (hA : A.card = d+1) (hB : B ⊆ A) (hC : C ⊆ A)
    (hb : B.card=d) (hc : C.card=d) (hne : B ≠ C) :
    (B∩C).card+1=d := by
  have hsub : B ∪ C ⊆ A := union_subset hB hC
  have hBsub : B ⊆ B∪C := subset_union_left
  have hstrict : B ⊂ B∪C := by
    refine ⟨hBsub, ?_⟩
    intro hh
    have hcb : C ⊆ B := subset_trans subset_union_right hh
    exact hne (eq_of_subset_of_card_le hcb (by omega)).symm
  have h1 := card_lt_card hstrict
  have h2 := card_le_card hsub
  have h3 := card_union_add_card_inter B C
  omega

theorem distinct_link_triangle_impossible {V : Type*} (R : V → V → Prop)
    (trianglefree : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → R a b → R a c → ¬ R b c)
    (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : R a b) (h2 : R a c) : ¬ R b c :=
  trianglefree a b c hab hac hbc h1 h2

def cycleAdj {n : ℕ} (a b : Fin n) : Prop :=
  (a.val+1)%n=b.val ∨ (b.val+1)%n=a.val

private theorem successor_mod_cases {n : ℕ} (a b : Fin n)
    (h : (a.val+1)%n=b.val) : a.val+1=b.val ∨ (a.val+1=n ∧ b.val=0) := by
  by_cases hn : a.val+1<n
  · left
    simpa [Nat.mod_eq_of_lt hn] using h
  · have ha := a.isLt
    have he : a.val+1=n := by omega
    right
    refine ⟨he,?_⟩
    rw [he,Nat.mod_self] at h
    exact h.symm

theorem long_cycle_triangle_free {n : ℕ} (hn : 4≤n) (a b c : Fin n)
    (h1 : cycleAdj a b) (h2 : cycleAdj a c) (h3 : cycleAdj b c) : False := by
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> rcases h3 with h3|h3 <;>
    rcases successor_mod_cases _ _ h1 with h1|⟨h1,h1'⟩ <;>
    rcases successor_mod_cases _ _ h2 with h2|⟨h2,h2'⟩ <;>
    rcases successor_mod_cases _ _ h3 with h3|⟨h3,h3'⟩ <;> omega

#print axioms long_cycle_triangle_free
#print axioms ridge_intersection_card
#print axioms distinct_link_triangle_impossible
end LeanMathProofs.Range1651_1700.N1673

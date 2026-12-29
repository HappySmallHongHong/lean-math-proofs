import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace LeanMathProofs.Range0551_0600.N0581
open scoped BigOperators

/-- Label the nine antipodal pairs by Fin 9; the two points of each pair
are distinguished by a Boolean coordinate. -/
def full (f : Fin 9 → Bool → Bool) (i : Fin 9) : Prop :=
  f i false=true ∧ f i true=true

def size (f : Fin 9 → Bool → Bool) : ℕ :=
  ∑ i, ((if f i false then 1 else 0)+(if f i true then 1 else 0))

def rectangle (f : Fin 9 → Bool → Bool) : Prop :=
  ∃ i j, i≠j ∧ full f i ∧ full f j

theorem guarantee (f : Fin 9 → Bool → Bool) (h : 11≤size f) : rectangle f := by
  classical
  by_contra hn
  have H : ∀ i j, full f i → full f j → i=j := by
    intro i j hi hj
    by_contra hne
    exact hn ⟨i,j,hne,hi,hj⟩
  let s : Finset (Fin 9) := Finset.univ.filter (full f)
  have hs : s.card≤1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    exact H i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  have hb : size f≤9+s.card := by
    unfold size
    calc
      (∑ i : Fin 9, ((if f i false then 1 else 0)+(if f i true then 1 else 0))) ≤
        ∑ i : Fin 9, (1+(if full f i then 1 else 0)) := by
        apply Finset.sum_le_sum
        intro i _
        unfold full
        cases h1 : f i false <;> cases h2 : f i true <;> simp [h1,h2]
      _ = 9+s.card := by
        rw [Finset.sum_add_distrib]
        simp [s,Finset.sum_boole]
  omega

def witness (i : Fin 9) (b : Bool) : Bool := !b || (i==0)

theorem ten_not_enough : size witness=10 ∧ ¬rectangle witness := by
  constructor
  · decide +kernel
  · rintro ⟨i,j,hij,hi,hj⟩
    simp [full,witness] at hi hj
    exact hij (hi.trans hj.symm)

#print axioms guarantee
#print axioms ten_not_enough
end LeanMathProofs.Range0551_0600.N0581

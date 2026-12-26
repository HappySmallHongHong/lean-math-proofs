import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
/-! Popper functions (finite-event/powerset formulation), see
https://arxiv.org/pdf/1608.02850#page=9 .
Every conditioning event is permitted; exceptional conditions give
the all-one function. Normal conditions have additive probability.
The chain law still holds, even for exceptional intermediate events.
-/
namespace Batch07.PopperConditionalProbability
open Set
open scoped Classical

structure Popper (X : Type) where
  p : Set X → Set X → ℝ
  pos : ∀ a b, 0 ≤ p a b
  bound : ∀ a b, p a b ≤ 1
  self : ∀ b, p b b = 1
  univ : ∀ b, p univ b = 1
  normal : ∀ b, (∀ a, p a b = 1) ∨
    (p ∅ b = 0 ∧ ∀ a c, Disjoint a c → p (a ∪ c) b = p a b + p c b)
  chain : ∀ a b c, p (a ∩ b) c = p a (b ∩ c) * p b c
  equivalentCond : ∀ a b, p a b = 1 → p b a = 1 → ∀ d, p d a = p d b

variable {X : Type} (P : Popper X)
theorem complement (a b : Set X) (h : P.p ∅ b = 0) :
    P.p a b + P.p aᶜ b = 1 := by
  rcases P.normal b with he|hn
  · have e := he ∅
    linarith
  · have e := hn.2 a aᶜ disjoint_compl_right
    rw [union_compl_self, P.univ] at e
    exact e.symm

theorem ratio (a b c : Set X) (h : P.p b c ≠ 0) :
    P.p a (b ∩ c) = P.p (a ∩ b) c / P.p b c := by
  rw [P.chain]
  exact (mul_div_cancel_right₀ _ h).symm

noncomputable def model : Popper Bool where
  p := fun a b => if true ∈ b then if true ∈ a then 1 else 0 else 1
  pos := by intro a b; by_cases ha : true ∈ a <;> by_cases hb : true ∈ b <;> simp [ha,hb]
  bound := by intro a b; by_cases ha : true ∈ a <;> by_cases hb : true ∈ b <;> simp [ha,hb]
  self := by intro b; by_cases h : true ∈ b <;> simp [h]
  univ := by intro b; by_cases h : true ∈ b <;> simp [h]
  normal := by
    intro b
    by_cases h : true ∈ b
    · right
      simp only [h,if_true,not_mem_empty,if_false]
      refine ⟨trivial,?_⟩
      intro a c hd
      have h' : ¬ (true ∈ a ∧ true ∈ c) := fun e => Set.disjoint_left.mp hd e.1 e.2
      by_cases ha : true ∈ a <;> by_cases hc : true ∈ c <;> simp_all
    · left; intro a; simp [h]
  chain := by
    intro a b c
    by_cases ha : true ∈ a <;> by_cases hb : true ∈ b <;> by_cases hc : true ∈ c <;>
      simp [ha,hb,hc]

  equivalentCond := by
    intro a b hab hba d
    by_cases ha : true ∈ a <;> by_cases hb : true ∈ b <;> by_cases hd : true ∈ d <;> simp_all

theorem exceptionalEmpty : model.p ∅ ∅ = 1 := by simp [model]
#print axioms complement
#print axioms ratio
#print axioms model
#print axioms exceptionalEmpty
end Batch07.PopperConditionalProbability

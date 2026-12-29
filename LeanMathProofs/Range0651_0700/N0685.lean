import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Push
/-! Bankston, Road systems and betweenness, §§1,4,5.
https://www.mscsnet.mu.edu/~paul/Paper/bmat-road022114.pdf
Finite-domain representation of additive and separative road systems.
-/
namespace LeanMathProofs.Range0651_0700.N0685
variable {α : Type*} [DecidableEq α]
structure IsRoad (R : Finset (Finset α)) : Prop where
  inhabited : Nonempty α
  nonempty : ∀ A ∈ R, A.Nonempty
  singleton : ∀ a : α, {a} ∈ R
  cover : ∀ a b : α, ∃ A ∈ R, a ∈ A ∧ b ∈ A

def Additive (R : Finset (Finset α)) : Prop :=
  ∀ A ∈ R, ∀ B ∈ R, (A ∩ B).Nonempty → A ∪ B ∈ R
def Btw (R : Finset (Finset α)) (a x b : α) : Prop :=
  ∀ A ∈ R, a ∈ A → b ∈ A → x ∈ A
def Separative (R : Finset (Finset α)) : Prop :=
  ∀ a b c : α, b ≠ c → ∃ A ∈ R,
    (a ∈ A ∧ b ∈ A ∧ c ∉ A) ∨ (a ∈ A ∧ c ∈ A ∧ b ∉ A)
def Antisymmetric (R : Finset (Finset α)) : Prop :=
  ∀ a b c : α, Btw R a b c → Btw R a c b → b = c

-- R6: any between point lies between at least one pair through any c.
theorem disjunctive (R : Finset (Finset α)) (ha : Additive R)
    {a x b c : α} (h : Btw R a x b) : Btw R a x c ∨ Btw R c x b := by
  classical
  by_cases h1 : Btw R a x c
  · exact Or.inl h1
  · right
    unfold Btw at h1
    push_neg at h1
    obtain ⟨A,hA,haa,hac,hax⟩ := h1
    intro C hC hcc hcb
    have hu := ha A hA C hC ⟨c,Finset.mem_inter.mpr ⟨hac,hcc⟩⟩
    have hx := h (A ∪ C) hu (Finset.mem_union.mpr (Or.inl haa)) (Finset.mem_union.mpr (Or.inr hcb))
    exact (Finset.mem_union.mp hx).resolve_left hax

-- Proposition 5.0.1.
omit [DecidableEq α] in
theorem separative_iff (R : Finset (Finset α)) : Separative R ↔ Antisymmetric R := by
  classical
  constructor
  · intro h a b c hab hac
    by_contra hn
    obtain ⟨A,hA,hcase⟩ := h a b c hn
    rcases hcase with ⟨ha,hb,hc⟩ | ⟨ha,hc,hb⟩
    · exact hc (hac A hA ha hb)
    · exact hb (hab A hA ha hc)
  · intro h a b c hn
    by_contra hc
    apply hn
    apply h a b c
    · intro A hA ha hc'
      by_contra hb
      exact hc ⟨A,hA,Or.inr ⟨ha,hc',hb⟩⟩
    · intro A hA ha hb
      by_contra hc'
      exact hc ⟨A,hA,Or.inl ⟨ha,hb,hc'⟩⟩

def roads : Finset (Finset (Fin 3)) :=
  {{0},{1},{2},{0,1},{1,2},{0,1,2}}
set_option synthInstance.maxSize 4096 in
theorem road_model : IsRoad roads where
  inhabited := ⟨0⟩
  nonempty := by unfold roads; decide
  singleton := by unfold roads; decide
  cover := by unfold roads; decide
set_option synthInstance.maxSize 4096 in
theorem additive_model : Additive roads := by unfold Additive roads; decide
set_option synthInstance.maxSize 4096 in
theorem separative_model : Separative roads := by unfold Separative roads; decide
theorem nontrivial_between : Btw roads 0 1 2 ∧ ¬ Btw roads 0 2 1 := by
  unfold Btw roads
  decide
#print axioms disjunctive
#print axioms separative_iff
#print axioms road_model
#print axioms additive_model
#print axioms separative_model
#print axioms nontrivial_between
end LeanMathProofs.Range0651_0700.N0685

import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
open scoped BigOperators
namespace LeanMathProofs.Range0201_0250.N0231
abbrev Square := Fin 10 × Fin 10
def Matching (M : Finset Square) : Prop :=
  ∀ a ∈ M, ∀ b ∈ M, a ≠ b → a.1≠b.1 ∧ a.2≠b.2

def row (S : Finset Square) (r : Fin 10) : Finset Square :=
  S.filter (fun a => a.1=r)

private theorem row_bound (S : Finset Square) (r : Fin 10) : (row S r).card ≤ 10 := by
  have h : (row S r).card ≤ (Finset.univ : Finset (Fin 10)).card := by
    apply Finset.card_le_card_of_injOn Prod.snd (fun _ _ => Finset.mem_univ _)
    intro a ha b hb hab
    have h1 := (Finset.mem_filter.mp ha).2
    have h2 := (Finset.mem_filter.mp hb).2
    exact Prod.ext (h1.trans h2.symm) hab
  simpa using h
private theorem rich_row (S : Finset Square) (k : ℕ) (h : 10*k < S.card) :
    ∃ r, k < (row S r).card := by
  classical
  by_contra hn
  push_neg at hn
  have hs : ∑ r : Fin 10, (row S r).card = S.card := by
    simp only [row]
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    simp
  have hb : ∑ r : Fin 10, (row S r).card ≤ ∑ _r : Fin 10,k :=
    Finset.sum_le_sum (fun i _ => hn i)
  simp at hb
  omega
private theorem fresh (S M : Finset Square) (r : Fin 10)
    (h : M.card < (row S r).card) :
    ∃ a ∈ row S r, ∀ b ∈ M, a.2 ≠ b.2 := by
  classical
  by_contra hn
  push_neg at hn
  have hl : (row S r).card ≤ (M.image Prod.snd).card := by
    apply Finset.card_le_card_of_injOn Prod.snd
    · intro a ha
      obtain ⟨b,hb,he⟩ := hn a ha
      exact Finset.mem_image.mpr ⟨b,hb,he.symm⟩
    · intro a ha b hb he
      exact Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) he
  have hu : (M.image Prod.snd).card ≤ M.card := Finset.card_image_le
  omega

theorem matching_bound (k : ℕ) (S : Finset Square) (h : 10*k<S.card) :
    ∃ M : Finset Square, M⊆S ∧ M.card=k+1 ∧ Matching M := by
  induction k generalizing S with
  | zero =>
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (by omega : 0<S.card)
    refine ⟨{a},by simpa using ha,by simp,?_⟩
    simp [Matching]
  | succ k ih =>
    obtain ⟨r,hr⟩ := rich_row S (k+1) h
    let T := S \ row S r
    have hT : 10*k<T.card := by
      have hsum : T.card+(row S r).card=S.card :=
        Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
      have hu := row_bound S r
      omega
    obtain ⟨M,hM,hcard,hmatch⟩ := ih T hT
    obtain ⟨a,ha,hfresh⟩ := fresh S M r (by omega)
    have har : a.1=r := (Finset.mem_filter.mp ha).2
    have hbrow : ∀ b ∈ M, b.1≠r := by
      intro b hb he
      have ht := Finset.mem_sdiff.mp (hM hb)
      exact ht.2 (Finset.mem_filter.mpr ⟨ht.1,he⟩)
    have hn : a∉M := fun hmem => hbrow a hmem har
    refine ⟨insert a M, ?_, by rw [Finset.card_insert_of_not_mem hn, hcard], ?_⟩
    · intro b hb
      rcases Finset.mem_insert.mp hb with rfl|hb
      · exact (Finset.mem_filter.mp ha).1
      · exact (Finset.mem_sdiff.mp (hM hb)).1
    · intro b hb c hc hbc
      rcases Finset.mem_insert.mp hb with he|hb
      · subst b
        rcases Finset.mem_insert.mp hc with he|hc
        · subst c; exact (hbc rfl).elim
        · exact ⟨fun he => hbrow c hc (he.symm.trans har), hfresh c hc⟩
      · rcases Finset.mem_insert.mp hc with he|hc
        · subst c; exact ⟨fun he => hbrow b hb (he.trans har), (hfresh b hb).symm⟩
        · exact hmatch b hb c hc hbc

theorem rooks (S : Finset Square) (h : 41≤S.card) :
    ∃ M : Finset Square, M⊆S ∧ M.card=5 ∧ Matching M := by
  exact matching_bound 4 S (by omega)
end LeanMathProofs.Range0201_0250.N0231
#print axioms LeanMathProofs.Range0201_0250.N0231.matching_bound
#print axioms LeanMathProofs.Range0201_0250.N0231.rooks

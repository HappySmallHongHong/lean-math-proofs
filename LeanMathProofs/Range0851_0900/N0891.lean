import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases
/-! Falmagne, Koppen, Villano, Doignon and Johannesen, Introduction to
Knowledge Spaces (1990), Definition 2, axioms S1–S3, Theorem 2.
https://www.stat.cmu.edu/~brian/nynke/726-2021/project%20HCI%20Prereqs%20%28Elaine%2C%20Smeet%20%26%20Zhou%29/2021-02-23/Falmagne90.pdf#page=7 .
A finite-domain surmise system uses alternative minimal prerequisites.
We prove that the resulting states are union-closed and recover each
clause precisely as a minimal state containing its question. -/
namespace LeanMathProofs.Range0851_0900.N0891
variable {Q : Type*} [DecidableEq Q]
structure SurmiseSystem (Q : Type*) [DecidableEq Q] where
  clause : Q → Finset Q → Prop
  existsClause : ∀ q, ∃ C, clause q C
  contains : ∀ q C, clause q C → q∈C
  compatible : ∀ q C, clause q C → ∀ r∈C, ∃ D, clause r D ∧ D⊆C
  minimal : ∀ q C D, clause q C → clause q D → D⊆C → D=C

def IsState (S : SurmiseSystem Q) (K : Finset Q) : Prop :=
  ∀ q∈K, ∃ C, S.clause q C ∧ C⊆K

theorem emptyState (S : SurmiseSystem Q) : IsState S ∅ := by simp [IsState]

theorem unionState (S : SurmiseSystem Q) (K L : Finset Q)
    (hK : IsState S K) (hL : IsState S L) : IsState S (K∪L) := by
  intro q hq
  rcases Finset.mem_union.mp hq with h|h
  · obtain ⟨C,hC,hsub⟩ := hK q h
    exact ⟨C,hC,fun a ha=>Finset.mem_union_left _ (hsub ha)⟩
  · obtain ⟨C,hC,hsub⟩ := hL q h
    exact ⟨C,hC,fun a ha=>Finset.mem_union_right _ (hsub ha)⟩

theorem univState [Fintype Q] (S : SurmiseSystem Q) : IsState S Finset.univ := by
  intro q _
  obtain ⟨C,hC⟩ := S.existsClause q
  exact ⟨C,hC,Finset.subset_univ _⟩

theorem clauseState (S : SurmiseSystem Q) (q : Q) (C : Finset Q)
    (h : S.clause q C) : IsState S C := S.compatible q C h

theorem recover (S : SurmiseSystem Q) (q : Q) (C : Finset Q) :
    S.clause q C ↔ IsState S C ∧ q∈C ∧
      ∀ D, IsState S D → q∈D → D⊆C → D=C := by
  constructor
  · intro hc
    refine ⟨clauseState S q C hc,S.contains _ _ hc,?_⟩
    intro D hD hq hsub
    obtain ⟨E,hE,hED⟩ := hD q hq
    have h := S.minimal q C E hc hE (fun a ha=>hsub (hED ha))
    rw [h] at hED
    exact Finset.Subset.antisymm hsub hED
  · rintro ⟨hC,hq,hmin⟩
    obtain ⟨D,hD,hsub⟩ := hC q hq
    have h := hmin D (clauseState S q D hD) (S.contains q D hD) hsub
    rwa [h] at hD

def alternativeClause (q : Fin 3) (C : Finset (Fin 3)) : Prop :=
  if q=0 then C={0,1} ∨ C={0,2} else C={q}

instance (q : Fin 3) (C : Finset (Fin 3)) : Decidable (alternativeClause q C) := by
  unfold alternativeClause; infer_instance

def model : SurmiseSystem (Fin 3) where
  clause := alternativeClause
  existsClause := by
    intro q
    fin_cases q
    · exact ⟨{0,1},by decide⟩
    · exact ⟨{1},by decide⟩
    · exact ⟨{2},by decide⟩
  contains := by decide
  compatible := by decide
  minimal := by decide

theorem nonIntersection :
    IsState model {0,1} ∧ IsState model {0,2} ∧ ¬IsState model {0} := by
  refine ⟨clauseState model 0 {0,1} (by change alternativeClause 0 {0,1}; decide),clauseState model 0 {0,2} (by change alternativeClause 0 {0,2}; decide),?_⟩
  intro h
  obtain ⟨C,hC,hsub⟩ := h 0 (by simp)
  change alternativeClause 0 C at hC
  have hh : C={0,1} ∨ C={0,2} := by simpa [alternativeClause] using hC
  rcases hh with h|h
  · subst C
    have := hsub (show (1:Fin 3) ∈ ({0,1}:Finset (Fin 3)) by decide)
    contradiction
  · subst C
    have := hsub (show (2:Fin 3) ∈ ({0,2}:Finset (Fin 3)) by decide)
    contradiction

#print axioms emptyState
#print axioms unionState
#print axioms univState
#print axioms clauseState
#print axioms recover
#print axioms model
#print axioms nonIntersection
end LeanMathProofs.Range0851_0900.N0891

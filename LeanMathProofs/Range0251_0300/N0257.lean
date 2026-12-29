import Lean
/- Source: https://www.researchgate.net/publication/226353549_Merotopological_Spaces
Near-family formulation of merotopies (M1–M4). Derive binary nearness's
finite-union axiom; common-point families are a model.
-/
namespace LeanMathProofs.Range0251_0300.N0257
abbrev Fam (α : Type) := (α→Prop)→Prop
def sub {α} (A B : α→Prop) := ∀ x,A x→B x
def un {α} (A B : α→Prop) := fun x=>A x∨B x
def pair {α} (A B : α→Prop) : Fam α := fun C=>C=A∨C=B
def cross {α} (F G : Fam α) : Fam α := fun C=>∃ A B,F A∧G B∧C=un A B
def refines {α} (F G : Fam α) := ∀ B,G B→∃ A,F A∧sub A B
structure Mero (α : Type) where
  near : Fam α→Prop
  upward : ∀ F G, near F → refines F G → near G
  common : ∀ F, (∃ x,∀ A,F A→A x) → near F
  noEmpty : ∀ F, F (fun _=>False) → ¬ near F
  prime : ∀ F G, near (cross F G) → near F ∨ near G
def close {α} (M : Mero α) (A B : α→Prop) := M.near (pair A B)
theorem unionClose {α} (M : Mero α) (A B C : α→Prop) :
    close M (un A B) C ↔ close M A C ∨ close M B C := by
  constructor
  · intro h
    apply M.prime (pair A C) (pair B C)
    apply M.upward _ _ h
    intro T hT
    obtain ⟨U,V,hU,hV,hT⟩:=hT
    subst T
    rcases hU with hU|hU <;> subst U <;> rcases hV with hV|hV <;> subst V
    · exact ⟨un A B,Or.inl rfl,fun _ h=>h⟩
    · exact ⟨C,Or.inr rfl,fun _ h=>Or.inr h⟩
    · exact ⟨C,Or.inr rfl,fun _ h=>Or.inl h⟩
    · exact ⟨C,Or.inr rfl,fun _ h=>Or.inl h⟩
  · intro h
    rcases h with h|h
    · apply M.upward _ _ h
      intro T hT; rcases hT with hT|hT <;> subst T
      · exact ⟨A,Or.inl rfl,fun _ h=>Or.inl h⟩
      · exact ⟨C,Or.inr rfl,fun _ h=>h⟩
    · apply M.upward _ _ h
      intro T hT; rcases hT with hT|hT <;> subst T
      · exact ⟨B,Or.inl rfl,fun _ h=>Or.inr h⟩
      · exact ⟨C,Or.inr rfl,fun _ h=>h⟩
def witness : Mero Bool where
  near F := ∃ x,∀ A,F A→A x
  upward := by
    intro F G h hr; obtain ⟨x,hx⟩:=h
    refine ⟨x,?_⟩
    intro A hA; obtain ⟨B,hB,hs⟩:=hr A hA
    exact hs x (hx B hB)
  common := by intros; assumption
  noEmpty := by intro F he h; obtain ⟨x,hx⟩:=h; exact hx _ he
  prime := by
    intro F G h
    obtain ⟨x,hx⟩:=h
    by_cases hF : ∀ A,F A→A x
    · exact Or.inl ⟨x,hF⟩
    · apply Or.inr; refine ⟨x,?_⟩
      intro B hB
      apply Classical.byContradiction
      intro hn
      apply hF
      intro A hA
      exact (hx (un A B) ⟨A,B,hA,hB,rfl⟩).elim id (fun h=>False.elim (hn h))
#print axioms unionClose
#print axioms witness
end LeanMathProofs.Range0251_0300.N0257

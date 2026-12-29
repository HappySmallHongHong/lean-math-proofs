import Lean
set_option autoImplicit false
/-!
# Efremovič proximity
Source: https://admin.iieta.org/journals/mmep/paper/10.18280/mmep.100645
Standard five axioms: symmetry, finite union law, nontriviality,
intersection-implies-near, and separation. The induced singleton closure is
idempotent; a discrete proximity on Bool is a model.
-/
namespace LeanMathProofs.Range0001_0050.N0049
def Union {α : Type} (A B : α → Prop) : α → Prop := fun x => A x ∨ B x
def Complement {α : Type} (A : α → Prop) : α → Prop := fun x => ¬ A x
def Sub {α : Type} (A B : α → Prop) := ∀ x, A x → B x
def Singleton {α : Type} (a : α) : α → Prop := fun x => x = a

structure EF (α : Type) where
  near : (α → Prop) → (α → Prop) → Prop
  symm : ∀ A B, near A B ↔ near B A
  union_rule : ∀ A B C, near A (Union B C) ↔ near A B ∨ near A C
  nonempty : ∀ A B, near A B → (∃ x, A x) ∧ (∃ x, B x)
  intersect_rule : ∀ A B, (∃ x, A x ∧ B x) → near A B
  separation : ∀ A B, ¬ near A B →
    ∃ E, (¬ near A E) ∧ ¬ near (Complement E) B

theorem mono_right {α : Type} (P : EF α) (A B C : α → Prop)
    (hs : Sub B C) (h : P.near A B) : P.near A C := by
  have hu : Union B C = C := by
    funext x
    apply propext
    exact ⟨fun h => h.elim (hs x) id, Or.inr⟩
  have hn := (P.union_rule A B C).2 (Or.inl h)
  rwa [hu] at hn

theorem mono_left {α : Type} (P : EF α) (A B C : α → Prop)
    (hs : Sub A B) (h : P.near A C) : P.near B C :=
  (P.symm C B).1 (mono_right P C A B hs ((P.symm A C).1 h))

def closure {α : Type} (P : EF α) (A : α → Prop) : α → Prop :=
  fun x => P.near (Singleton x) A

theorem closure_extensive {α : Type} (P : EF α) (A : α → Prop) : Sub A (closure P A) := by
  intro x h
  exact P.intersect_rule (Singleton x) A ⟨x,rfl,h⟩

theorem closure_idem {α : Type} (P : EF α) (A : α → Prop) :
    closure P (closure P A) = closure P A := by
  classical
  funext x
  apply propext
  constructor
  · intro hx
    apply Classical.byContradiction
    intro h
    obtain ⟨E, hxE, hEA⟩ := P.separation (Singleton x) A h
    have hs : Sub (closure P A) E := by
      intro y hy
      apply Classical.byContradiction
      intro hn
      have hsub : Sub (Singleton y) (Complement E) := by
        intro z hz; change z = y at hz; subst z; exact hn
      exact hEA (mono_left P (Singleton y) (Complement E) A hsub hy)
    exact hxE (mono_right P (Singleton x) (closure P A) E hs hx)
  · exact closure_extensive P (closure P A) x

def discreteModel : EF Bool where
  near := fun A B => ∃ x, A x ∧ B x
  symm := by intro A B; constructor <;> intro ⟨x,h1,h2⟩ <;> exact ⟨x,h2,h1⟩
  union_rule := by
    intro A B C; constructor
    · intro ⟨x,hx,h⟩
      exact h.elim (fun hb => Or.inl ⟨x,hx,hb⟩) (fun hc => Or.inr ⟨x,hx,hc⟩)
    · intro h; rcases h with ⟨x,hx,hb⟩ | ⟨x,hx,hc⟩
      · exact ⟨x,hx,Or.inl hb⟩
      · exact ⟨x,hx,Or.inr hc⟩
  nonempty := by intro A B ⟨x,h1,h2⟩; exact ⟨⟨x,h1⟩,⟨x,h2⟩⟩
  intersect_rule := by intro A B h; exact h
  separation := by
    classical
    intro A B h
    refine ⟨Complement A, ?_, ?_⟩
    · intro ⟨x,ha,hn⟩; exact hn ha
    · intro ⟨x,hn,hb⟩
      apply h
      refine ⟨x,?_,hb⟩
      apply Classical.byContradiction
      intro hna
      exact hn hna

#print axioms closure_idem
#print axioms discreteModel
end LeanMathProofs.Range0001_0050.N0049

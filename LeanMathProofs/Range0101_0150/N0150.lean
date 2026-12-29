import Lean
/- Source: https://www.sciencedirect.com/science/article/pii/S095070511500204X
Covering rough lower approximations (union of blocks contained in the target).
Derive idempotence, yet show failure to preserve intersection in a nonpartition cover.
-/
namespace LeanMathProofs.Range0101_0150.N0150
structure Cover (α : Type) where
  block : (α → Prop) → Prop
  noEmpty : ∀ B, block B → ∃ x, B x
  covers : ∀ x, ∃ B, block B ∧ B x
def lower {α} (C : Cover α) (A : α → Prop) (x : α) :=
  ∃ B, C.block B ∧ B x ∧ ∀ y, B y → A y
theorem lowerIdem {α} (C : Cover α) (A : α → Prop) :
    lower C (lower C A) = lower C A := by
  funext x; apply propext
  constructor
  · intro h
    obtain ⟨B,hB,hx,hs⟩ := h
    exact hs x hx
  · intro h
    obtain ⟨B,hB,hx,hs⟩ := h
    exact ⟨B,hB,hx,fun y hy => ⟨B,hB,hy,hs⟩⟩
def a (x : Fin 3) := x=0 ∨ x=1
def b (x : Fin 3) := x=1 ∨ x=2
def witness : Cover (Fin 3) where
  block B := B=a ∨ B=b
  noEmpty := by
    intro B h
    rcases h with e|e
    · subst B; exact ⟨0,Or.inl rfl⟩
    · subst B; exact ⟨1,Or.inl rfl⟩
  covers := by
    intro x
    have h : x=0 ∨ x=1 ∨ x=2 := by omega
    rcases h with h|h|h
    · exact ⟨a,Or.inl rfl,Or.inl h⟩
    · exact ⟨a,Or.inl rfl,Or.inr h⟩
    · exact ⟨b,Or.inr rfl,Or.inr h⟩
theorem notMeetPreserving :
    lower witness a 1 ∧ lower witness b 1 ∧ ¬ lower witness (fun x => a x ∧ b x) 1 := by
  refine ⟨⟨a,Or.inl rfl,Or.inr rfl,fun _ h => h⟩,
    ⟨b,Or.inr rfl,Or.inl rfl,fun _ h => h⟩,?_⟩
  intro h
  obtain ⟨B,hB,_,hs⟩ := h
  rcases hB with e|e
  · subst B
    have hz := (hs 0 (Or.inl rfl)).2
    change (0 : Fin 3)=1 ∨ (0 : Fin 3)=2 at hz
    omega
  · subst B
    have hz := (hs 2 (Or.inr rfl)).1
    change (2 : Fin 3)=0 ∨ (2 : Fin 3)=1 at hz
    omega
#print axioms lowerIdem
#print axioms witness
#print axioms notMeetPreserving
end LeanMathProofs.Range0101_0150.N0150

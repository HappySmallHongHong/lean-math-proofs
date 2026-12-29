import Lean
/- Source: https://www.mdpi.com/2075-1680/13/10/698
Choquet grill axioms. Derive sector filter intersection and complement characterization.
-/
namespace LeanMathProofs.Range0201_0250.N0222
def union {α} (A B : α→Prop) := fun x=>A x ∨ B x
def inter {α} (A B : α→Prop) := fun x=>A x ∧ B x
def co {α} (A : α→Prop) := fun x=>¬ A x
structure Grill (α : Type) where
  G : (α→Prop)→Prop
  existsG : ∃ A, G A
  empty : ¬ G (fun _=>False)
  up : ∀ A B, G A → (∀ x,A x→B x) → G B
  prime : ∀ A B, G (union A B) → G A ∨ G B
def sector {α} (G : Grill α) (A : α→Prop) := ∀ B, G.G B → ∃ x,A x ∧ B x
theorem sectorIff {α} (G : Grill α) (A : α→Prop) : sector G A ↔ ¬ G.G (co A) := by
  constructor
  · intro h hc; obtain ⟨x,hx,hn⟩ := h (co A) hc; exact hn hx
  · intro h B hB
    apply Classical.byContradiction
    intro hn
    apply h (G.up B (co A) hB _)
    intro x hx ha
    exact hn ⟨x,ha,hx⟩
theorem sectorMeet {α} (G : Grill α) (A B : α→Prop)
    (ha : sector G A) (hb : sector G B) : sector G (inter A B) := by
  apply (sectorIff G _).mpr
  intro h
  have e : co (inter A B)=union (co A) (co B) := by
    funext x; apply propext; constructor
    · intro h; by_cases ha : A x
      · exact Or.inr (fun hb=>h ⟨ha,hb⟩)
      · exact Or.inl ha
    · intro h hx; exact h.elim (fun hn=>hn hx.1) (fun hn=>hn hx.2)
  rw [e] at h
  exact (G.prime _ _ h).elim ((sectorIff G A).mp ha) ((sectorIff G B).mp hb)
theorem sectorUp {α} (G : Grill α) (A B : α→Prop) (ha : sector G A) (h : ∀ x,A x→B x) :
    sector G B := by intro C hc; obtain ⟨x,hx,hy⟩ := ha C hc; exact ⟨x,h x hx,hy⟩
def witness : Grill Bool where
  G A := ∃ x,A x
  existsG := ⟨fun _=>True,true,trivial⟩
  empty := by intro h; obtain ⟨_,h⟩:=h; exact h
  up := by intro A B h hs; obtain ⟨x,hx⟩:=h; exact ⟨x,hs x hx⟩
  prime := by intro A B h; obtain ⟨x,hx⟩:=h; exact hx.elim (fun h=>Or.inl ⟨x,h⟩) (fun h=>Or.inr ⟨x,h⟩)
#print axioms sectorIff
#print axioms sectorMeet
#print axioms sectorUp
#print axioms witness
end LeanMathProofs.Range0201_0250.N0222

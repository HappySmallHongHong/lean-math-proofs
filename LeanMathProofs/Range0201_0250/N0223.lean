import Lean
/- Source: https://topology.nipissingu.ca/tp/reprints/v53/tp53018.pdf#page=5
Bornology and coarse proximity axioms (Grzegrzolka–Siegert).
Bounded perturbations do not affect coarseness; coarse neighborhoods contain
their source up to bounded difference. Model: unbounded intersection on Nat.
-/
namespace LeanMathProofs.Range0201_0250.N0223
def un {α} (A B : α→Prop) := fun x=>A x∨B x
def inter {α} (A B : α→Prop) := fun x=>A x∧B x
def co {α} (A : α→Prop) := fun x=>¬ A x
structure CP (α : Type) where
  bounded : (α→Prop)→Prop
  bSing : ∀ x, bounded (fun y=>y=x)
  bEmpty : bounded (fun _=>False)
  bSub : ∀ A B, bounded B → (∀ x,A x→B x) → bounded A
  bUnion : ∀ A B, bounded A → bounded B → bounded (un A B)
  close : (α→Prop)→(α→Prop)→Prop
  symm : ∀ A B, close A B → close B A
  unbounded : ∀ A B, close A B → ¬ bounded A ∧ ¬ bounded B
  intersection : ∀ A B, ¬ bounded (inter A B) → close A B
  unionLaw : ∀ A B C, close (un A B) C ↔ close A C ∨ close B C
  strong : ∀ A B, ¬ close A B → ∃ E, ¬ close A E ∧ ¬ close (co E) B
theorem boundedPerturb {α} (P : CP α) (A B D : α→Prop) (hd : P.bounded D) :
    P.close (un A D) B ↔ P.close A B := by
  rw [P.unionLaw]
  exact ⟨fun h=>h.elim id (fun h=>False.elim ((P.unbounded _ _ h).1 hd)),Or.inl⟩
theorem coarseNeighborhood {α} (P : CP α) (A B : α→Prop) (h : ¬ P.close A (co B)) :
    P.bounded (inter A (co B)) := by
  apply Classical.byContradiction
  intro hn; exact h (P.intersection _ _ hn)
def boundedNat (A : Nat→Prop) := ∃ N : Nat,∀ x,A x→x≤N
def witness : CP Nat where
  bounded := boundedNat
  bSing := by intro x; exact ⟨x,fun y h=>by omega⟩
  bEmpty := ⟨0,fun _ h=>False.elim h⟩
  bSub := by intro A B h hs; obtain ⟨N,hN⟩:=h; exact ⟨N,fun x hx=>hN x (hs x hx)⟩
  bUnion := by
    intro A B ha hb
    obtain ⟨N,hN⟩:=ha; obtain ⟨M,hM⟩:=hb
    exact ⟨N+M, fun x h=>h.elim (fun h=>by have q:=hN x h; omega) (fun h=>by have q:=hM x h; omega)⟩
  close A B := ¬ boundedNat (inter A B)
  symm := by
    intro A B h h'
    obtain ⟨N,hN⟩:=h'
    exact h ⟨N,fun x h=>hN x ⟨h.2,h.1⟩⟩
  unbounded := by
    intro A B h
    constructor
    · intro ha; obtain ⟨N,hN⟩:=ha; exact h ⟨N,fun x hx=>hN x hx.1⟩
    · intro hb; obtain ⟨N,hN⟩:=hb; exact h ⟨N,fun x hx=>hN x hx.2⟩
  intersection := by intros; assumption
  unionLaw := by
    intro A B C
    constructor
    · intro h
      by_cases ha : boundedNat (inter A C)
      · apply Or.inr; intro hb
        obtain ⟨N,hN⟩:=ha; obtain ⟨M,hM⟩:=hb
        exact h ⟨N+M,fun x hx=>hx.1.elim (fun ha=>by have q:=hN x ⟨ha,hx.2⟩; omega) (fun hb=>by have q:=hM x ⟨hb,hx.2⟩; omega)⟩
      · exact Or.inl ha
    · intro h hB
      obtain ⟨N,hN⟩:=hB
      exact h.elim (fun h=>h ⟨N,fun x hx=>hN x ⟨Or.inl hx.1,hx.2⟩⟩) (fun h=>h ⟨N,fun x hx=>hN x ⟨Or.inr hx.1,hx.2⟩⟩)
  strong := by
    intro A B h
    refine ⟨co A, ?_, ?_⟩
    · intro hh; exact hh ⟨0,fun x hx=>False.elim (hx.2 hx.1)⟩
    · intro hh
      have h' : boundedNat (inter A B) := Classical.byContradiction (fun hh=>h hh)
      obtain ⟨N,hN⟩:=h'
      exact hh ⟨N,fun x hx=>hN x ⟨Classical.byContradiction hx.1,hx.2⟩⟩
#print axioms boundedPerturb
#print axioms coarseNeighborhood
#print axioms witness
end LeanMathProofs.Range0201_0250.N0223

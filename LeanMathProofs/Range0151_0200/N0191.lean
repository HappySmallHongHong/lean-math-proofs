import Lean
/- Source: https://fs.unm.edu/HyperstructuresSuperhyperstructures.pdf#page=49
Semihypergroup axioms: nonempty hyperproducts and relational associativity.
Prove lifted set products associative and closed on nonempty subsets. -/
namespace LeanMathProofs.Range0151_0200.N0191
structure SH (α : Type) where
  mul : α → α → α → Prop
  nonempty : Nonempty α
  has : ∀ x y, ∃ z, mul x y z
  assoc : ∀ x y z w, (∃ t, mul x y t ∧ mul t z w) ↔ (∃ t, mul y z t ∧ mul x t w)
def prod {α} (H : SH α) (A B : α → Prop) (z : α) :=
  ∃ x y, A x ∧ B y ∧ H.mul x y z
theorem liftAssoc {α} (H : SH α) (A B C : α → Prop) :
    prod H (prod H A B) C = prod H A (prod H B C) := by
  funext w; apply propext
  constructor
  · intro h
    obtain ⟨t,z,⟨x,y,hx,hy,hm⟩,hz,ht⟩ := h
    obtain ⟨s,hs,hw⟩ := (H.assoc x y z w).mp ⟨t,hm,ht⟩
    exact ⟨x,s,hx,⟨y,z,hy,hz,hs⟩,hw⟩
  · intro h
    obtain ⟨x,s,hx,⟨y,z,hy,hz,hs⟩,hw⟩ := h
    obtain ⟨t,ht,hm⟩ := (H.assoc x y z w).mpr ⟨s,hs,hw⟩
    exact ⟨t,z,⟨x,y,hx,hy,ht⟩,hz,hm⟩
theorem nonemptyLift {α} (H : SH α) (A B : α → Prop)
    (hA : ∃ x, A x) (hB : ∃ y, B y) : ∃ z, prod H A B z := by
  obtain ⟨x,hx⟩ := hA; obtain ⟨y,hy⟩ := hB
  obtain ⟨z,hz⟩ := H.has x y
  exact ⟨z,x,y,hx,hy,hz⟩
def totalWitness : SH Bool where
  mul _ _ _ := True
  nonempty := ⟨false⟩
  has := by intro x y; exact ⟨false, trivial⟩
  assoc := by intro x y z w; constructor <;> intro h <;> exact ⟨false,trivial,trivial⟩
#print axioms liftAssoc
#print axioms nonemptyLift
#print axioms totalWitness
end LeanMathProofs.Range0151_0200.N0191

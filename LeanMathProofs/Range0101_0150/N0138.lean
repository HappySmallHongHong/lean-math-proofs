import Lean
/- Source: https://pmc.ncbi.nlm.nih.gov/articles/PMC4138953/
Tolerance-relation rough sets. Prove lower/upper approximation adjunction;
symmetry, not transitivity, suffices. -/
namespace LeanMathProofs.Range0101_0150.N0138
structure Tolerance (α : Type) where
  rel : α → α → Prop
  refl : ∀ x, rel x x
  symm : ∀ x y, rel x y → rel y x
def upper {α} (T : Tolerance α) (A : α → Prop) (x : α) :=
  ∃ y, T.rel x y ∧ A y
def lower {α} (T : Tolerance α) (A : α → Prop) (x : α) :=
  ∀ y, T.rel x y → A y
theorem adjunction {α} (T : Tolerance α) (A B : α → Prop) :
    (∀ x, upper T A x → B x) ↔ (∀ x, A x → lower T B x) := by
  constructor
  · intro h x hx y hy
    exact h y ⟨x,T.symm x y hy,hx⟩
  · intro h x hx
    obtain ⟨y,hy,hA⟩ := hx
    exact h y hA x (T.symm x y hy)
def discrete : Tolerance Bool where
  rel := Eq
  refl := Eq.refl
  symm := by intro x y h; exact h.symm
def adjacent : Tolerance Nat where
  rel x y := x ≤ y+1 ∧ y ≤ x+1
  refl := by intro; omega
  symm := by intro x y h; exact ⟨h.2,h.1⟩
theorem noIdem : upper adjacent (upper adjacent (fun x => x=0)) 2 ∧
    ¬ upper adjacent (fun x => x=0) 2 := by
  constructor
  · exact ⟨1,by change 2 ≤ 1+1 ∧ 1 ≤ 2+1; decide,0,by change 1 ≤ 0+1 ∧ 0 ≤ 1+1; decide,rfl⟩
  · intro h; obtain ⟨y,hy,hz⟩ := h
    change 2 ≤ y+1 ∧ y ≤ 2+1 at hy
    omega
#print axioms adjunction
#print axioms adjacent
#print axioms noIdem
#print axioms discrete
end LeanMathProofs.Range0101_0150.N0138

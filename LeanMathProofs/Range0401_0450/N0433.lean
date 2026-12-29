import Lean
/-! Larsen–Thomsen modal transition systems, e.g.
https://maude.sip.ucm.es/~miguelpt/papers/mts-cc.pdf#page=4 .
Must transitions are also may transitions. Refinement matches may steps
forward and must steps backward; composition is proved.
-/
namespace LeanMathProofs.Range0401_0450.N0433
structure MTS (A X : Type) where
  nonempty : Nonempty X
  may : X → A → X → Prop
  must : X → A → X → Prop
  consistent : ∀ x a y, must x a y → may x a y

structure Refines {A X Y : Type} (M : MTS A X) (N : MTS A Y) (R : X→Y→Prop) : Prop where
  mayForward : ∀ x y a x', R x y → M.may x a x' → ∃ y', N.may y a y' ∧ R x' y'
  mustBackward : ∀ x y a y', R x y → N.must y a y' → ∃ x', M.must x a x' ∧ R x' y'

theorem compose {A X Y Z : Type} (M : MTS A X) (N : MTS A Y) (P : MTS A Z)
    (R : X→Y→Prop) (S : Y→Z→Prop) (hR : Refines M N R) (hS : Refines N P S) :
    Refines M P (fun x z => ∃ y, R x y ∧ S y z) := by
  constructor
  · intro x z a x' hx hx'
    obtain ⟨y,hxy,hyz⟩ := hx
    obtain ⟨y',h1,h2⟩ := hR.mayForward x y a x' hxy hx'
    obtain ⟨z',h3,h4⟩ := hS.mayForward y z a y' hyz h1
    exact ⟨z',h3,y',h2,h4⟩
  · intro x z a z' hx hz'
    obtain ⟨y,hxy,hyz⟩ := hx
    obtain ⟨y',h1,h2⟩ := hS.mustBackward y z a z' hyz hz'
    obtain ⟨x',h3,h4⟩ := hR.mustBackward x y a y' hxy h1
    exact ⟨x',h3,y',h4,h2⟩

def optional : MTS Bool Unit where
  nonempty := ⟨()⟩
  may := fun _ a _ => a=true
  must := fun _ _ _ => False
  consistent := by intro x a y h; exact False.elim h

def implementation : MTS Bool Unit where
  nonempty := ⟨()⟩
  may := fun _ a _ => a=true
  must := fun _ a _ => a=true
  consistent := by intro x a y h; exact h

theorem implements : Refines implementation optional (fun _ _ => True) := by
  constructor
  · intro x y a x' _ h
    exact ⟨(),h,trivial⟩
  · intro x y a y' _ h
    exact False.elim h

theorem reverseFails : ¬ Refines optional implementation (fun _ _ => True) := by
  intro h
  obtain ⟨x,hx,_⟩ := h.mustBackward () () true () trivial rfl
  exact hx

#print axioms compose
#print axioms implements
#print axioms reverseFails
end LeanMathProofs.Range0401_0450.N0433

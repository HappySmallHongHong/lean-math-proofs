import Lean
set_option autoImplicit false
/-!
# Leech skew lattice
Source: https://arxiv.org/pdf/1702.04949#page=2
Associative idempotent meet/join with four absorption identities need not
be commutative. Prove natural partial order, equality of its meet and join
definitions, and an actual noncommutative rectangular skew-lattice model.
-/
namespace LeanMathProofs.Range0051_0100.N0071
structure Skew (α : Type) where
  witness : α
  meet : α → α → α
  join : α → α → α
  meet_idem : ∀ x, meet x x = x
  join_idem : ∀ x, join x x = x
  meet_assoc : ∀ x y z, meet (meet x y) z = meet x (meet y z)
  join_assoc : ∀ x y z, join (join x y) z = join x (join y z)
  absorb1 : ∀ x y, meet x (join x y) = x
  absorb2 : ∀ x y, join x (meet x y) = x
  absorb3 : ∀ x y, join (meet x y) y = y
  absorb4 : ∀ x y, meet (join x y) y = y

def below {α : Type} (L : Skew α) (x y : α) : Prop := L.meet x y=x ∧ L.meet y x=x

theorem below_refl {α : Type} (L : Skew α) (x : α) : below L x x :=
  ⟨L.meet_idem x,L.meet_idem x⟩

theorem below_antisymm {α : Type} (L : Skew α) (x y : α)
    (h1 : below L x y) (h2 : below L y x) : x = y :=
  h1.1.symm.trans h2.2

theorem below_trans {α : Type} (L : Skew α) (x y z : α)
    (h1 : below L x y) (h2 : below L y z) : below L x z := by
  obtain ⟨hxy,hyx⟩ := h1
  obtain ⟨hyz,hzy⟩ := h2
  constructor
  · calc
      L.meet x z = L.meet (L.meet x y) z := by rw [hxy]
      _ = L.meet x (L.meet y z) := L.meet_assoc x y z
      _ = x := by rw [hyz,hxy]
  · calc
      L.meet z x = L.meet z (L.meet y x) := by rw [hyx]
      _ = L.meet (L.meet z y) x := (L.meet_assoc z y x).symm
      _ = x := by rw [hzy,hyx]

theorem below_iff_join {α : Type} (L : Skew α) (x y : α) :
    below L x y ↔ L.join x y = y ∧ L.join y x = y := by
  constructor
  · intro ⟨h1,h2⟩
    constructor
    · have h := L.absorb3 x y; rwa [h1] at h
    · have h := L.absorb2 y x; rwa [h2] at h
  · intro ⟨h1,h2⟩
    constructor
    · have h := L.absorb1 x y; rwa [h1] at h
    · have h := L.absorb4 y x; rwa [h2] at h

def rectangularModel : Skew (Bool × Bool) where
  witness := (false,false)
  meet := fun x y => (x.1,y.2)
  join := fun x y => (y.1,x.2)
  meet_idem := by intro x; cases x; rfl
  join_idem := by intro x; cases x; rfl
  meet_assoc := by intro x y z; rfl
  join_assoc := by intro x y z; rfl
  absorb1 := by intro x y; cases x; rfl
  absorb2 := by intro x y; cases x; rfl
  absorb3 := by intro x y; cases y; rfl
  absorb4 := by intro x y; cases y; rfl

theorem genuinely_noncommutative :
    rectangularModel.meet (false,false) (true,true) ≠ rectangularModel.meet (true,true) (false,false) :=
  by decide

#print axioms below_refl
#print axioms below_antisymm
#print axioms below_trans
#print axioms below_iff_join
#print axioms rectangularModel
#print axioms genuinely_noncommutative
end LeanMathProofs.Range0051_0100.N0071

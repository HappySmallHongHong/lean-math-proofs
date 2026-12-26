import Lean
/-! Minguzzi, Lorentzian causality theory, Def4.34 (Kronheimer–Penrose),
https://s3.cern.ch/inspire-prod-files-7/7a575d682fd15aaad8463a778fac1609#page=118 .
Causal partial order J, irreflexive chronological relation I,
two-sided J-ideal. Horismos is J minus I. -/
namespace Batch09.KronheimerPenroseCausalSpace
structure CS (A : Type) where
  J : A→A→Prop
  I : A→A→Prop
  refl : ∀ x,J x x
  trans : ∀ x y z,J x y→J y z→J x z
  antisymm : ∀ x y,J x y→J y x→x=y
  irrefl : ∀ x,¬I x x
  sub : ∀ x y,I x y→J x y
  left : ∀ x y z,J x y→I y z→I x z
  right : ∀ x y z,I x y→J y z→I x z
variable {A : Type} (C : CS A)
def E (x y : A) := C.J x y∧¬C.I x y
theorem horismosInterval (x y z : A) (h : E C x z) (hxy : C.J x y) (hyz : C.J y z) :
    E C x y∧E C y z :=
  ⟨⟨hxy,fun hi=>h.2 (C.right x y z hi hyz)⟩,⟨hyz,fun hi=>h.2 (C.left x y z hxy hi)⟩⟩
theorem chronoAsymm (x y : A) (h : C.I x y) : ¬C.I y x :=
  fun k=>C.irrefl x (C.right x y x h (C.sub y x k))
def model : CS (Nat×Nat) where
  J := fun x y=>x.1≤y.1 ∧ x.2≤y.2
  I := fun x y=>x.1<y.1 ∧ x.2<y.2
  refl := fun _=>⟨Nat.le_refl _,Nat.le_refl _⟩
  trans := by intro x y z h k; exact ⟨Nat.le_trans h.1 k.1,Nat.le_trans h.2 k.2⟩
  antisymm := by intro x y h k; exact Prod.ext (Nat.le_antisymm h.1 k.1) (Nat.le_antisymm h.2 k.2)
  irrefl := by intro x h; omega
  sub := by intro x y h; exact ⟨Nat.le_of_lt h.1,Nat.le_of_lt h.2⟩
  left := by intro x y z h k; exact ⟨Nat.lt_of_le_of_lt h.1 k.1,Nat.lt_of_le_of_lt h.2 k.2⟩
  right := by intro x y z h k; exact ⟨Nat.lt_of_lt_of_le h.1 k.1,Nat.lt_of_lt_of_le h.2 k.2⟩
theorem horismosNotTransitive : E model (0,0) (1,0) ∧ E model (1,0) (1,1) ∧ ¬E model (0,0) (1,1) := by
  unfold E model; decide
#print axioms horismosInterval
#print axioms chronoAsymm
#print axioms model
#print axioms horismosNotTransitive
end Batch09.KronheimerPenroseCausalSpace

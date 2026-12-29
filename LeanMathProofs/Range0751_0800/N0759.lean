import Mathlib.Tactic
namespace LeanMathProofs.Range0751_0800.N0759
structure EA (α : Type*) [SemilatticeInf α] [OrderTop α] where
  equivOp : α→α→α
  symm : ∀ x y, equivOp x y=equivOp y x
  refl : ∀ x, equivOp x x=⊤
  unit : ∀ x, equivOp x ⊤=x
  between : ∀ x y z, x≤y → y≤z → equivOp x z ≤ equivOp y z ∧ equivOp x z ≤ equivOp x y
  meet_nonexp : ∀ x y z, equivOp x y ≤ equivOp (x ⊓ z) (y ⊓ z)
  eq_nonexp : ∀ x y z, equivOp x y ≤ equivOp (equivOp x z) (equivOp y z)
variable {α : Type*} [SemilatticeInf α] [OrderTop α] (A : EA α)
theorem eq_top_iff (x y : α) : A.equivOp x y=⊤ ↔ x=y := by
  constructor
  · intro h
    have h' : A.equivOp y x=⊤ := (A.symm y x).trans h
    have h1 := A.eq_nonexp x ⊤ y
    rw [A.unit x,h,A.symm ⊤ y,A.unit y,A.symm ⊤ y,A.unit y] at h1
    have h2 := A.eq_nonexp y ⊤ x
    rw [A.unit y,h',A.symm ⊤ x,A.unit x,A.symm ⊤ x,A.unit x] at h2
    exact le_antisymm h1 h2
  · rintro rfl; exact A.refl x
def imp (x y : α) : α := A.equivOp x (x⊓y)
theorem imp_top_iff (x y : α) : imp A x y=⊤ ↔ x≤y := by
  rw [imp,eq_top_iff A,eq_comm,inf_eq_left]
theorem imp_unit (x : α) : imp A ⊤ x=x := by
  simp [imp,A.symm ⊤ x,A.unit]
theorem imp_mono (x y z : α) (h : y≤z) : imp A x y≤ imp A x z := by
  have h1 : x⊓y≤x⊓z := inf_le_inf_left x h
  have h2 := (A.between (x⊓y) (x⊓z) x h1 inf_le_left).1
  simpa [imp,A.symm (x⊓y) x,A.symm (x⊓z) x] using h2
def boolEq (x y : Bool) : Bool := decide (x=y)
def model : EA Bool where
  equivOp := boolEq
  symm := by decide +kernel
  refl := by decide +kernel
  unit := by decide +kernel
  between := by decide +kernel
  meet_nonexp := by decide +kernel
  eq_nonexp := by decide +kernel
theorem distinct : model.equivOp false true ≠ ⊤ := by decide
#print axioms eq_top_iff
#print axioms imp_top_iff
#print axioms imp_unit
#print axioms imp_mono
#print axioms model
#print axioms distinct
end LeanMathProofs.Range0751_0800.N0759

import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! Indexed multiquandles (two indices = diquandle). Source: "Affine G-multibiquandle
modules for colored links I", arXiv:2610.29011, Definition 2.3, §2:
https://arxiv.org/abs/2610.29011
Each indexed quandle has a right inverse and all pairs distribute.
-/
namespace LeanMathProofs.Range0651_0700.N0669
structure MQ (I X : Type*) where
  nonemptyIndex : Nonempty I
  nonemptyBase : Nonempty X
  op : I → X → X → X
  inv : I → X → X → X
  diag : ∀ i x, op i x x = x
  leftInv : ∀ i x y, inv i (op i x y) y = x
  rightInv : ∀ i x y, op i (inv i x y) y = x
  distribution : ∀ i j x y z, op j (op i x y) z = op i (op j x z) (op j y z)

theorem inverseMixed (Q : MQ I X) (i j : I) (x y z : X) :
    Q.inv j (Q.op i x y) z = Q.op i (Q.inv j x z) (Q.inv j y z) := by
  have h := Q.distribution i j (Q.inv j x z) (Q.inv j y z) z
  rw [Q.rightInv,Q.rightInv] at h
  have h' := congrArg (fun v => Q.inv j v z) h
  simpa only [Q.leftInv] using h'.symm

noncomputable def affine (I K : Type*) [Field K] [Nonempty I]
    (a : I → K) (ha : ∀ i, a i ≠ 0) : MQ I K where
  nonemptyIndex := inferInstance
  nonemptyBase := ⟨0⟩
  op i x y := a i*x+(1-a i)*y
  inv i x y := (a i)⁻¹*x+(1-(a i)⁻¹)*y
  diag := by intro i x; ring
  leftInv := by intro i x y; field_simp [ha i]; ring
  rightInv := by intro i x y; field_simp [ha i]; ring
  distribution := by intro i j x y z; ring

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
noncomputable def model : MQ Bool (ZMod 5) := affine Bool (ZMod 5) (fun b => if b then 2 else 3) (by intro i; cases i <;> decide)
theorem distinctOperations : model.op true 1 0 ≠ model.op false 1 0 := by
  change (2 : ZMod 5)*1+(1-2)*0 ≠ 3*1+(1-3)*0
  decide
#print axioms inverseMixed
#print axioms affine
#print axioms model
#print axioms distinctOperations
end LeanMathProofs.Range0651_0700.N0669

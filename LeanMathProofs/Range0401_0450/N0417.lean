import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Set.Basic
import Mathlib.Tactic

namespace LeanMathProofs.Range0401_0450.N0417

/-- In an associative multiplicative system partitioned into two ternary-closed
classes, at least one class is already closed under binary multiplication. -/
theorem binary_closed_of_ternary_partition {M : Type*} [Semigroup M]
    (S T U : Set M) (hS : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S)
    (hPart : T ∪ U = S) (hDisj : Disjoint T U)
    (hT : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, x * y * z ∈ T)
    (hU : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, x * y * z ∈ U) :
    (∀ x ∈ T, ∀ y ∈ T, x * y ∈ T) ∨
      (∀ x ∈ U, ∀ y ∈ U, x * y ∈ U) := by
  classical
  by_contra! h
  obtain ⟨⟨x,hx,y,hy,hxy⟩,⟨z,hz,w,hw,hzw⟩⟩ := h
  have hxS : x ∈ S := hPart ▸ Or.inl hx
  have hyS : y ∈ S := hPart ▸ Or.inl hy
  have hzS : z ∈ S := hPart ▸ Or.inr hz
  have hwS : w ∈ S := hPart ▸ Or.inr hw
  have hxyU : x*y ∈ U := by
    have hh : x*y ∈ T ∪ U := hPart.symm ▸ hS x hxS y hyS
    exact hh.resolve_left hxy
  have hzwT : z*w ∈ T := by
    have hh : z*w ∈ T ∪ U := hPart.symm ▸ hS z hzS w hwS
    exact hh.resolve_right hzw
  have h1 := hT (z*w) hzwT x hx y hy
  have h2 := hU z hz w hw (x*y) hxyU
  rw [mul_assoc] at h1
  exact Set.disjoint_left.mp hDisj h1 h2

#print axioms binary_closed_of_ternary_partition
end LeanMathProofs.Range0401_0450.N0417

import Mathlib.Data.Real.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! Takahashi convex metric spaces (1970), Definition 1 in
https://www.mdpi.com/2073-8994/13/3/498 .
The convexity inequality forces exact endpoint distances along every
chosen interpolating segment.
-/
namespace LeanMathProofs.Range0301_0350.N0322

structure ConvexStructure (X : Type) [MetricSpace X] where
  W : X → X → Set.Icc (0 : ℝ) 1 → X
  convex : ∀ u x y t, dist u (W x y t) ≤ t.val * dist u x + (1 - t.val) * dist u y

variable {X : Type} [MetricSpace X] (C : ConvexStructure X)
theorem endpointDistances (x y : X) (t : Set.Icc (0 : ℝ) 1) :
    dist x (C.W x y t) = (1 - t.val) * dist x y ∧
    dist y (C.W x y t) = t.val * dist x y := by
  have hx := C.convex x x y t
  have hy := C.convex y x y t
  rw [dist_self, mul_zero, zero_add] at hx
  rw [dist_self, mul_zero, add_zero, dist_comm y x] at hy
  have ht := dist_triangle x (C.W x y t) y
  rw [dist_comm (C.W x y t) y] at ht
  constructor <;> apply le_antisymm <;> first | exact hx | exact hy | linarith

noncomputable def model : ConvexStructure ℝ where
  W := fun x y t => t.val*x + (1-t.val)*y
  convex := by
    intro u x y t
    simp only [Real.dist_eq]
    have e : u - (t.val*x + (1-t.val)*y) = t.val*(u-x) + (1-t.val)*(u-y) := by ring
    rw [e]
    calc
      _ ≤ |t.val*(u-x)| + |(1-t.val)*(u-y)| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg t.property.1, abs_of_nonneg (sub_nonneg.mpr t.property.2)]

#print axioms endpointDistances
#print axioms model
end LeanMathProofs.Range0301_0350.N0322

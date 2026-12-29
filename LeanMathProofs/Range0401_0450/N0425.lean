import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! F-norm, scalar-continuity at zero formulation,
https://www.degruyterbrill.com/document/doi/10.1515/dema-2006-0417/pdf#page=3 .
An absolute norm assumption is not made. Derive a translation-invariant
distance with reverse triangle estimate. -/
namespace LeanMathProofs.Range0401_0450.N0425
structure FN (V : Type) [AddCommGroup V] [Module ℝ V] where
  p : V→ℝ
  pos : ∀ x, 0≤p x
  sep : ∀ x, p x=0 ↔ x=0
  shrink : ∀ (a : ℝ) x, |a|≤1 → p (a • x)≤p x
  tri : ∀ x y, p (x+y)≤p x+p y
  scalarZero : ∀ x ε, 0<ε → ∃ δ>0, ∀ a : ℝ, |a|<δ → p (a • x)<ε
variable {V : Type} [AddCommGroup V] [Module ℝ V] (F : FN V)
theorem neg (x : V) : F.p (-x)=F.p x := by
  apply le_antisymm
  · simpa using F.shrink (-1) x (by norm_num)
  · simpa using F.shrink (-1) (-x) (by norm_num)
theorem reverseTriangle (x y : V) : |F.p x-F.p y|≤F.p (x-y) := by
  apply abs_le.mpr
  constructor
  · have h := F.tri (y-x) x
    rw [sub_add_cancel] at h
    have e : y-x=-(x-y) := (neg_sub x y).symm
    rw [e,neg F] at h
    linarith
  · have h := F.tri (x-y) y
    rw [sub_add_cancel] at h
    linarith
noncomputable def model : FN ℝ where
  p := abs
  pos := abs_nonneg
  sep := fun _ => abs_eq_zero
  shrink := by
    intro a x ha
    change |a*x|≤|x|
    rw [abs_mul]
    nlinarith [mul_le_mul_of_nonneg_right ha (abs_nonneg x)]
  tri := abs_add_le
  scalarZero := by
    intro x ε he
    refine ⟨ε/(|x|+1),div_pos he (by linarith [abs_nonneg x]),?_⟩
    intro a ha
    change |a*x|<ε
    rw [abs_mul]
    have hp : 0 < |x| + 1 := by linarith [abs_nonneg x]
    have h := (lt_div_iff₀ hp).mp ha
    nlinarith [abs_nonneg a]
#print axioms neg
#print axioms reverseTriangle
#print axioms model
end LeanMathProofs.Range0401_0450.N0425

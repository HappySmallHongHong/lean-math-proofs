import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! Admissible fundamental symmetry of an indefinite inner product,
Dereziński et al., Propagators in Curved Spacetimes from Operator Theory, §1.7,
https://doi.org/10.1007/s00023-025-01647-y .
Real algebraic (not Hilbert-complete) version. -/
namespace LeanMathProofs.Range0401_0450.N0426
structure FS (V : Type) [AddCommGroup V] [Module ℝ V] where
  q : V → V → ℝ
  J : V → V
  add : ∀ x y z, q (x+y) z=q x z+q y z
  smul : ∀ (a:ℝ) x y, q (a • x) y=a*q x y
  sym : ∀ x y, q x y=q y x
  jadd : ∀ x y, J (x+y)=J x+J y
  jsmul : ∀ (a:ℝ) x, J (a • x)=a • J x
  inv : ∀ x, J (J x)=x
  preserve : ∀ x y, q (J x) (J y)=q x y
  pos : ∀ x, 0≤q x (J x)
  sep : ∀ x, q x (J x)=0 ↔ x=0
variable {V : Type} [AddCommGroup V] [Module ℝ V] (F : FS V)
def h (x y : V) := F.q x (F.J y)
theorem hSym (x y : V) : h F x y=h F y x := by
  unfold h
  rw [← F.preserve x (F.J y),F.inv,F.sym]
theorem hIsometry (x y : V) : h F (F.J x) (F.J y)=h F x y := by
  unfold h
  rw [← F.preserve x (F.J y)]
theorem hAdd (x y z : V) : h F (x+y) z=h F x z+h F y z := F.add x y (F.J z)
noncomputable def model : FS (ℝ×ℝ) where
  q := fun x y => x.1*y.1-x.2*y.2
  J := fun x => (x.1,-x.2)
  add := by intros; simp; ring
  smul := by intros; simp; ring
  sym := by intros; ring
  jadd := by intros; ext <;> simp [add_comm]
  jsmul := by intros; ext <;> simp
  inv := by intros; ext <;> simp
  preserve := by intros; ring
  pos := by intro x; dsimp; nlinarith [sq_nonneg x.1,sq_nonneg x.2]
  sep := by
    intro x; constructor
    · intro hx
      change x.1*x.1-x.2*(-x.2)=0 at hx
      apply Prod.ext
      · change x.1=0; nlinarith [sq_nonneg x.2]
      · change x.2=0; nlinarith [sq_nonneg x.1]
    · intro hx; rw [hx]; simp
#print axioms hSym
#print axioms hIsometry
#print axioms hAdd
#print axioms model
end LeanMathProofs.Range0401_0450.N0426

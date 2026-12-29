import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Tactic.Ring
/-! Buliga, λ-Scale calculus, Definition 1.3 Γ-idempotent right quasigroup,
https://www.imar.ro/~mbuliga/le.pdf#page=2 .
An indexed family of idempotent right quasigroups over a commutative
group, not a single quandle; left self-distributivity is not assumed. -/
namespace LeanMathProofs.Range0501_0550.N0517
structure IRQ (G X : Type) [CommGroup G] where
  dilation : G→X→X→X
  divide : G→X→X→X
  idem : ∀ g x,dilation g x x=x ∧ divide g x x=x
  inv : ∀ g x y,dilation g x (divide g x y)=y ∧ divide g x (dilation g x y)=y
  unit : ∀ x y,dilation 1 x y=y
  comp : ∀ g h x y,dilation g x (dilation h x y)=dilation (g*h) x y
variable {G X : Type} [CommGroup G] (S : IRQ G X)
theorem divideInverseScale (g : G) (x y : X) :
  S.divide g x y=S.dilation g⁻¹ x y := by
  have h:=S.comp g g⁻¹ x y
  rw [mul_inv_cancel,S.unit] at h
  calc
    S.divide g x y = S.divide g x (S.dilation g x (S.dilation g⁻¹ x y)) := congrArg (S.divide g x) h.symm
    _ = _ := (S.inv g x _).2
theorem commuteScales (g h : G) (x y : X) :
    S.dilation g x (S.dilation h x y)=S.dilation h x (S.dilation g x y) := by
  rw [S.comp,S.comp,mul_comm]
theorem scaleCancellation (g : G) (x y z : X) (h : S.dilation g x y=S.dilation g x z) : y=z := by
  rw [←(S.inv g x y).2,←(S.inv g x z).2,h]
noncomputable def model : IRQ ℝˣ ℝ where
  dilation := fun g x y=>x+(g:ℝ)*(y-x)
  divide := fun g x y=>x+(↑(g⁻¹):ℝ)*(y-x)
  idem := by intro g x; simp
  inv := by
    intro g x y
    have e : (g:ℝ)*(↑(g⁻¹):ℝ)=1 := by simpa only [Units.val_mul,Units.val_one] using congrArg Units.val (mul_inv_cancel g)
    constructor
    · calc
        _ = x+((g:ℝ)*(↑(g⁻¹):ℝ))*(y-x) := by ring
        _ = y := by rw [e]; ring
    · calc
        _ = x+((g:ℝ)*(↑(g⁻¹):ℝ))*(y-x) := by ring
        _ = y := by rw [e]; ring
  unit := by intro x y; simp
  comp := by intro g h x y; simp only [Units.val_mul]; ring
#print axioms divideInverseScale
#print axioms commuteScales
#print axioms scaleCancellation
#print axioms model
end LeanMathProofs.Range0501_0550.N0517

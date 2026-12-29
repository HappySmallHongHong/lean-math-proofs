import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
/-! Real Lumer-Giles semi-inner product, Dragomir, 
https://rgmia.org/papers/v20/v20a161.pdf .
Linearity in first variable, homogeneity in second, positivity and Schwarz
inequality in its equivalent squared form. We prove a squared triangle bound.
-/
namespace LeanMathProofs.Range0301_0350.N0302
structure LG (V : Type) [AddCommGroup V] [Module ℝ V] where
  ip : V → V → ℝ
  addFirst : ∀ x y z, ip (x+y) z = ip x z + ip y z
  smulFirst : ∀ x y (a : ℝ), ip (a • x) y = a * ip x y
  smulSecond : ∀ x y (a : ℝ), ip x (a • y) = a * ip x y
  nonneg : ∀ x, 0 ≤ ip x x
  definite : ∀ x, ip x x = 0 ↔ x = 0
  schwarz : ∀ x y, ip x y ^ 2 ≤ ip x x * ip y y

variable {V : Type} [AddCommGroup V] [Module ℝ V] (L : LG V)
theorem zeroFirst (x : V) : L.ip 0 x = 0 := by
  have h := L.smulFirst x x 0
  rw [zero_smul, zero_mul] at h
  exact h

theorem squareTriangleBound (x y : V) :
    L.ip (x+y) (x+y) ≤ 2 * (L.ip x x + L.ip y y) := by
  let a := L.ip x (x+y)
  let b := L.ip y (x+y)
  let q := L.ip (x+y) (x+y)
  have hq : q = a+b := L.addFirst x y (x+y)
  have h0 : 0 ≤ q := L.nonneg _
  have ha : a^2 ≤ L.ip x x * q := L.schwarz x (x+y)
  have hb : b^2 ≤ L.ip y y * q := L.schwarz y (x+y)
  by_cases h : q=0
  · have hp : 0 ≤ 2*(L.ip x x + L.ip y y) := by linarith [L.nonneg x,L.nonneg y]
    change q ≤ _
    rw [h]
    exact hp
  · have hpos : 0 < q := lt_of_le_of_ne h0 (Ne.symm h)
    change q ≤ _
    apply le_of_mul_le_mul_right _ hpos
    nlinarith [sq_nonneg (a-b)]

noncomputable def model : LG ℝ where
  ip := (· * ·)
  addFirst := by intros; ring
  smulFirst := by intros; change (_ * _) * _ = _ * (_ * _); ring
  smulSecond := by intros; change _ * (_ * _) = _ * (_ * _); ring
  nonneg := fun x => mul_self_nonneg x
  definite := by intro x; simp [mul_eq_zero]
  schwarz := by intros; ring_nf; exact le_rfl

#print axioms zeroFirst
#print axioms squareTriangleBound
#print axioms model
end LeanMathProofs.Range0301_0350.N0302

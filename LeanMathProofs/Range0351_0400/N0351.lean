import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
/-! Finite-valued real convex modular (Musielak–Orlicz),
https://nnov.hse.ru/data/2013/01/10/1245227274/Modular%20metric%20spaces%20I.pdf#page=2 .
For a convex modular, scaling down contracts at least linearly; modulars
are not required to be norms. Square on ℝ is an explicit countermodel to
norm homogeneity.
-/
namespace LeanMathProofs.Range0351_0400.N0351
structure CM (V : Type) [AddCommGroup V] [Module ℝ V] where
  rho : V → ℝ
  nonneg : ∀ x, 0 ≤ rho x
  sep : ∀ x, rho x=0 ↔ x=0
  symm : ∀ x, rho (-x)=rho x
  convex : ∀ x y (a : ℝ), 0 ≤ a → a ≤ 1 →
    rho (a • x + (1-a) • y) ≤ a*rho x+(1-a)*rho y

variable {V : Type} [AddCommGroup V] [Module ℝ V] (M : CM V)
theorem shrink (x : V) (a : ℝ) (h0 : 0≤a) (h1 : a≤1) :
    M.rho (a • x) ≤ a*M.rho x := by
  have h := M.convex x 0 a h0 h1
  rw [smul_zero,add_zero,(M.sep 0).mpr rfl,mul_zero,add_zero] at h
  exact h

theorem midpoint (x y : V) :
    2*M.rho ((1/2:ℝ) • (x+y)) ≤ M.rho x + M.rho y := by
  have h := M.convex x y (1/2) (by norm_num) (by norm_num)
  have e : (1-(1/2:ℝ)) = (1/2:ℝ) := by norm_num
  rw [e,← smul_add] at h
  linarith

noncomputable def model : CM ℝ where
  rho := fun x => x^2
  nonneg := sq_nonneg
  sep := by intro x; simp
  symm := by intro x; ring
  convex := by
    intro x y a h0 h1
    change (a*x+(1-a)*y)^2 ≤ a*x^2+(1-a)*y^2
    have h := mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) (sq_nonneg (x-y))
    nlinarith

theorem notNorm : model.rho ((2:ℝ) • (1:ℝ)) ≠ 2*model.rho 1 := by norm_num [model]

#print axioms shrink
#print axioms midpoint
#print axioms model
#print axioms notNorm
end LeanMathProofs.Range0351_0400.N0351

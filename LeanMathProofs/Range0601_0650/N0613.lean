import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
/-! Robinson spaces with a specified compatible linear order.
Source: "Modules in Robinson Spaces", https://doi.org/10.1137/22M1494348
The dissimilarity is symmetric, nonnegative, zero on the diagonal;
the ordered Robinson condition controls every nested interval.
-/
namespace LeanMathProofs.Range0601_0650.N0613
structure RD (X : Type*) [LinearOrder X] where
  d : X → X → ℝ
  nonneg : ∀ x y, 0 ≤ d x y
  diagonal : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  robinson : ∀ x y z, x ≤ y → y ≤ z → max (d x y) (d y z) ≤ d x z

theorem nestedDiameter [LinearOrder X] (R : RD X) {a x y b : X}
    (h₁ : a ≤ x) (h₂ : x ≤ y) (h₃ : y ≤ b) :
    R.d x y ≤ R.d a b := by
  exact (le_max_left _ _).trans ((R.robinson x y b h₂ h₃).trans
    ((le_max_right _ _).trans (R.robinson a x b h₁ (h₂.trans h₃))))

theorem intervalBall [LinearOrder X] (R : RD X) {x a b y : X} {r : ℝ}
    (ha : a ≤ y) (hb : y ≤ b) (h₁ : R.d x a ≤ r) (h₂ : R.d x b ≤ r) :
    R.d x y ≤ r := by
  rcases le_total x y with h | h
  · exact (le_max_left _ _).trans ((R.robinson x y b h hb).trans h₂)
  · rw [R.symm x y]
    have h₃ := (le_max_right (R.d a y) (R.d y x)).trans (R.robinson a y x ha h)
    rw [R.symm a x] at h₃
    exact h₃.trans h₁

noncomputable def model : RD ℝ where
  d x y := |x-y|
  nonneg := fun _ _ => abs_nonneg _
  diagonal := by simp
  symm := abs_sub_comm
  robinson x y z hxy hyz := by
    rw [abs_of_nonpos (sub_nonpos.mpr hxy), abs_of_nonpos (sub_nonpos.mpr hyz),
      abs_of_nonpos (sub_nonpos.mpr (hxy.trans hyz)), max_le_iff]
    constructor <;> linarith
#print axioms nestedDiameter
#print axioms intervalBall
#print axioms model
end LeanMathProofs.Range0601_0650.N0613

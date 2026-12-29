import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Semicontinuous
import Mathlib.Tactic.Linarith
/-! Kada–Suzuki–Takahashi w-distance (1996). Suzuki, w-distance/t-distance review,
https://www.eco.nihon-u.ac.jp/wp-content/uploads/2024/03/98_25.pdf#page=3
Metric background, not a new metric; the second variable is lower semicontinuous.
-/
namespace LeanMathProofs.Range0601_0650.N0621
structure WD (X : Type*) [MetricSpace X] where
  p : X → X → ℝ
  nonneg : ∀ x y, 0 ≤ p x y
  triangle : ∀ x y z, p x z ≤ p x y + p y z
  lsc : ∀ x, LowerSemicontinuous (p x)
  small : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ z x y, p z x ≤ δ → p z y ≤ δ → dist x y ≤ ε

theorem coincidentZero [MetricSpace X] (W : WD X) {z x y : X}
    (hx : W.p z x = 0) (hy : W.p z y = 0) : x = y := by
  by_contra hn
  have hpos := dist_pos.mpr hn
  obtain ⟨δ,hδ,h⟩ := W.small (dist x y / 2) (by linarith)
  have hh := h z x y (by rw [hx]; linarith) (by rw [hy]; linarith)
  linarith

noncomputable def model (X : Type*) [MetricSpace X] : WD X where
  p x y := dist x y + 1
  nonneg x y := by linarith [dist_nonneg (x := x) (y := y)]
  triangle x y z := by linarith [dist_triangle x y z]
  lsc x := (continuous_const.dist continuous_id |>.add continuous_const).lowerSemicontinuous
  small ε hε := by
    refine ⟨ε/2, by linarith, ?_⟩
    intro z x y hx hy
    have h := dist_triangle x z y
    rw [dist_comm x z] at h
    linarith

theorem positiveDiagonal [MetricSpace X] (x : X) : (model X).p x x = 1 := by
  simp [model]
#print axioms coincidentZero
#print axioms model
#print axioms positiveDiagonal
end LeanMathProofs.Range0601_0650.N0621

import Mathlib

/-! Finite residual and training-increment means: invariant under nonzero common linear scaling; absolute mean benchmark explicitly nonzero.
Source: https://otext.robjhyndman.com/publications/another-look-at-measures-of-forecast-accuracy/ (Hyndman–Koehler 2006 §3 MASE). -/
namespace LeanMathProofs.Range1451_1500.N1500

open scoped BigOperators
noncomputable def meanAbs {ι : Type*} (s : Finset ι) (e : ι → ℝ) := (∑ i ∈ s, |e i|)/s.card
noncomputable def mase {ι κ : Type*} (s : Finset ι) (t : Finset κ) (e : ι → ℝ) (d : κ → ℝ) := meanAbs s e / meanAbs t d
theorem abs_scale {ι : Type*} (s : Finset ι) (e : ι → ℝ) (c : ℝ) :
    meanAbs s (fun i => c*e i) = |c| * meanAbs s e := by
  unfold meanAbs
  simp only [abs_mul,← Finset.mul_sum]
  ring
theorem scale_invariance {ι κ : Type*} (s : Finset ι) (t : Finset κ) (e : ι → ℝ) (d : κ → ℝ)
    (c : ℝ) (hc : c ≠ 0) (hd : meanAbs t d ≠ 0) :
    mase s t (fun i => c*e i) (fun i => c*d i) = mase s t e d := by
  unfold mase
  rw [abs_scale,abs_scale]
  field_simp [abs_ne_zero.mpr hc,hd]
  ring
#print axioms abs_scale
#print axioms scale_invariance

end LeanMathProofs.Range1451_1500.N1500

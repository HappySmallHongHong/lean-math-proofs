import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic
/- DOI 10.7153/jmi-2024-18-68, Example 1, p.1202. Sharp threshold for strong F-concavity. -/
namespace LeanMathProofs.Range0401_0450.N0434
open Real Set Filter
open scoped Topology
theorem solution {a c : ℝ} (ha : 1 < a) (hc : 0 < c) :
    ConcaveOn ℝ (Icc 0 1) (fun x => sqrt x+c*x^a) ↔ c ≤ 1/(4*a*(a-1)) := by
  let f : ℝ → ℝ := fun x => x^(1/2:ℝ)+c*x^a
  let g : ℝ → ℝ := fun x => (1/2:ℝ)*x^(-1/2:ℝ)+c*a*x^(a-1)
  let h : ℝ → ℝ := fun x => -(1/4:ℝ)*x^(-3/2:ℝ)+c*a*(a-1)*x^(a-2)
  have df (x : ℝ) (hx : 0 < x) : HasDerivAt f (g x) x := by
    unfold f g
    convert (hasDerivAt_rpow_const (x := x) (p := 1/2) (Or.inl hx.ne')).add
      ((hasDerivAt_rpow_const (x := x) (p := a) (Or.inl hx.ne')).const_mul c) using 1
    norm_num
    ring
  have dg (x : ℝ) (hx : 0 < x) : HasDerivAt g (h x) x := by
    unfold g h
    convert ((hasDerivAt_rpow_const (x := x) (p := -1/2) (Or.inl hx.ne')).const_mul (1/2)).add
      ((hasDerivAt_rpow_const (x := x) (p := a-1) (Or.inl hx.ne')).const_mul (c*a)) using 1
    norm_num
    ring
  have eqF : (fun x : ℝ => sqrt x+c*x^a) = f := by
    funext x
    rw [sqrt_eq_rpow]
  rw [eqF]
  have hpos : 0 < a*(a-1) := mul_pos (by linarith) (by linarith)
  have hden : 0 < 4*a*(a-1) := by nlinarith
  constructor
  · intro H
    apply (le_div_iff₀ hden).mpr
    by_contra! hn
    have h1 : 0 < h 1 := by simp [h]; nlinarith
    have hgcont : ContinuousAt h (1:ℝ) := by
      unfold h
      fun_prop (disch := norm_num)
    have hp : ∀ᶠ x in 𝓝 (1:ℝ), 0 < h x :=
      continuousAt_const.eventually_lt hgcont h1
    obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hp
    let d := min (ε/2) (1/2:ℝ)
    have hd : 0 < d := lt_min (by linarith) (by norm_num)
    have hd1 : d ≤ 1/2 := min_le_right _ _
    have hde : d ≤ ε/2 := min_le_left _ _
    let l := 1-d
    have hl : 0 < l := by dsimp [l]; linarith
    have hl1 : l < 1 := by dsimp [l]; linarith
    have hmono : StrictMonoOn g (Icc l 1) :=
      strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
        (fun x hx => (dg x (hl.trans_le hx.1)).continuousAt.continuousWithinAt)
        (fun x hx => by rw [interior_Icc] at hx; exact (dg x (hl.trans hx.1)).hasDerivWithinAt)
        (fun x hx => by
          rw [interior_Icc] at hx
          apply hball
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith [hx.2] : x-1≤0)]
          dsimp [l] at hx
          linarith [hx.1])
    have hanti : AntitoneOn g (Icc l 1) := by
      have H' : ConcaveOn ℝ (Icc l 1) f := H.subset (fun x hx => ⟨hl.le.trans hx.1,hx.2⟩) (convex_Icc _ _)
      intro x hx y hy hxy
      have ha' := H'.antitoneOn_deriv (fun z hz => (df z (hl.trans_le hz.1)).differentiableAt) hx hy hxy
      rwa [(df x (hl.trans_le hx.1)).deriv,(df y (hl.trans_le hy.1)).deriv] at ha'
    have hle := hanti (left_mem_Icc.mpr hl1.le) (right_mem_Icc.mpr hl1.le) hl1.le
    have hlt := hmono (left_mem_Icc.mpr hl1.le) (right_mem_Icc.mpr hl1.le) hl1
    linarith
  · intro H
    have hbound := (le_div_iff₀ hden).mp H
    apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 1)
    · unfold f
      fun_prop (disch := linarith)
    · intro x hx
      rw [interior_Icc] at hx
      exact (df x hx.1).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (dg x hx.1).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx' := hx.1
      have hr : x^(a-2) ≤ x^(-3/2:ℝ) :=
        rpow_le_rpow_of_exponent_ge hx' hx.2.le (by linarith)
      have hpow : 0 ≤ x^(-3/2:ℝ) := rpow_nonneg hx'.le _
      have hmul := mul_le_mul_of_nonneg_left hr (show 0 ≤ c*a*(a-1) from mul_nonneg (mul_nonneg hc.le (by linarith)) (by linarith))
      have hmul2 := mul_le_mul_of_nonneg_right (show c*a*(a-1) ≤ 1/4 by nlinarith) hpow
      unfold h
      linarith
#print axioms solution
end LeanMathProofs.Range0401_0450.N0434

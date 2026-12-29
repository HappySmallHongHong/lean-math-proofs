import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/- C. Chesneau, AMSJ 14 (2025), 405–415, Theorem 3.9, pp.413–414,
https://doi.org/10.37418/amsj.14.4.5. Monotonicity of the shifted sigmoid ratio. -/
namespace LeanMathProofs.Range0301_0350.N0349
open Set
noncomputable def sig (g : ℝ → ℝ) (x : ℝ) := (1+Real.exp (-g x))⁻¹
private noncomputable def k (x : ℝ) := -Real.log (1+Real.exp (-x))

private theorem kd (x : ℝ) : HasDerivAt k (Real.exp (-x)/(1+Real.exp (-x))) x := by
  have H := (((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg).const_add 1).log
    (show 1+Real.exp (-x) ≠ 0 by positivity)
  convert H.neg using 1
  simp; ring
private theorem kdd (x : ℝ) :
    HasDerivAt (fun x => Real.exp (-x)/(1+Real.exp (-x)))
      (-Real.exp (-x)/(1+Real.exp (-x))^2) x := by
  have D := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg
  have H := D.div (D.const_add 1) (show 1+Real.exp (-x) ≠ 0 by positivity)
  convert H using 1
  simp
  field_simp; ring
private theorem kconc : ConcaveOn ℝ univ k := by
  apply concaveOn_of_hasDerivWithinAt2_nonpos convex_univ
    (fun x _ => (kd x).continuousAt.continuousWithinAt)
    (fun x _ => (kd x).hasDerivWithinAt)
    (fun x _ => (kdd x).hasDerivWithinAt)
  intro x _
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.exp_pos _).le) (by positivity)
private theorem kmono : Monotone k := by
  apply monotone_of_hasDerivAt_nonneg kd
  intro x
  positivity


theorem solution (g : ℝ → ℝ) (hg : ConcaveOn ℝ univ g) :
    Antitone (fun x => sig g (x+1)/sig g x) := by
  let L : ℝ → ℝ := fun x => Real.log (sig g x)
  have hc : ConcaveOn ℝ univ L := by
    refine ⟨hg.1,?_⟩
    intro x hx y hy a b ha hb hab
    simp only [L,sig,Real.log_inv]
    change a • k (g x)+b • k (g y) ≤ k (g (a • x+b • y))
    exact (kconc.2 (mem_univ _) (mem_univ _) ha hb hab).trans (kmono (hg.2 hx hy ha hb hab))
  intro x y hxy
  have dpos (t : ℝ) : 0 < sig g t := by unfold sig; positivity
  have H1 := hc.neg.secant_mono (show x ∈ univ by trivial) (show x+1 ∈ univ by trivial)
    (show y+1 ∈ univ by trivial) (show x+1 ≠ x by linarith) (show y+1 ≠ x by linarith)
    (show x+1≤y+1 by linarith)
  have H2 := hc.neg.secant_mono (show y+1 ∈ univ by trivial) (show x ∈ univ by trivial)
    (show y ∈ univ by trivial) (show x ≠ y+1 by linarith) (show y ≠ y+1 by linarith) hxy
  have E1 : (-(L (x+1)) - -L x) / (x+1-x) ≤ (-(L (y+1)) - -L x)/(y+1-x) := H1
  have E2 : (-(L (y+1)) - -L x)/(y+1-x) ≤ (-(L (y+1)) - -L y)/(y+1-y) := by
    calc
      _ = (-L x - -L (y+1))/(x-(y+1)) := by rw [← neg_div_neg_eq]; ring_nf
      _ ≤ (-L y - -L (y+1))/(y-(y+1)) := H2
      _ = _ := by rw [← neg_div_neg_eq]; ring_nf
  have E3 := E1.trans E2
  have T1 : x+1-x=1 := by ring
  have T2 : y+1-y=1 := by ring
  rw [T1,T2,div_one,div_one] at E3
  have hL : L (y+1)-L y ≤ L (x+1)-L x := by linarith
  have hlog : Real.log (sig g (y+1)/sig g y) ≤ Real.log (sig g (x+1)/sig g x) := by
    rw [Real.log_div (dpos _).ne' (dpos _).ne', Real.log_div (dpos _).ne' (dpos _).ne']
    exact hL
  exact (Real.log_le_log_iff (div_pos (dpos _) (dpos _)) (div_pos (dpos _) (dpos _))).mp hlog
#print axioms solution
end LeanMathProofs.Range0301_0350.N0349

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/- C. Chesneau, AMSJ 14 (2025), 405–415, Theorems 3.3 and 3.4, p.411,
https://doi.org/10.37418/amsj.14.4.5. Log-concavity and harmonic
concavity of a generalized sigmoid under concavity of g.
The latter is recorded as convexity of reciprocal sigmoid. -/
namespace LeanMathProofs.Range0301_0350.N0348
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

theorem solution (s : Set ℝ) (g : ℝ → ℝ) (hg : ConcaveOn ℝ s g) :
    ConcaveOn ℝ s (fun x => Real.log (sig g x)) ∧
    ConvexOn ℝ s (fun x => (sig g x)⁻¹) := by
  constructor
  · refine ⟨hg.1,?_⟩
    intro x hx y hy a b ha hb hab
    simp only [sig,Real.log_inv]
    change a • k (g x)+b • k (g y) ≤ k (g (a • x+b • y))
    exact (kconc.2 (mem_univ _) (mem_univ _) ha hb hab).trans (kmono (hg.2 hx hy ha hb hab))
  · have H : ConvexOn ℝ s (fun x => Real.exp (-g x)) := by
      refine ⟨hg.1,?_⟩
      intro x hx y hy a b ha hb hab
      have K := hg.2 hx hy ha hb hab
      have L : -g (a • x+b • y) ≤ a • (-g x)+b • (-g y) := by
        simp only [smul_eq_mul] at K ⊢
        linarith
      exact (Real.exp_le_exp.mpr L).trans (convexOn_exp.2 (mem_univ _) (mem_univ _) ha hb hab)
    simpa [sig,add_comm] using H.add_const 1

/-- The source's AG- and AH-concavity in its arithmetic/geometric/harmonic
mean notation, rather than only the equivalent transformed functions. -/
theorem source_means (s : Set ℝ) (g : ℝ → ℝ) (hg : ConcaveOn ℝ s g)
    (x y : ℝ) (hx:x∈s) (hy:y∈s) :
    Real.sqrt (sig g x * sig g y) ≤ sig g ((x+y)/2) ∧
    2*sig g x*sig g y/(sig g x + sig g y) ≤ sig g ((x+y)/2) := by
  have H := solution s g hg
  have hp (t : ℝ) : 0<sig g t := by unfold sig; positivity
  have Hlog := H.1.2 hx hy (show 0≤(1/2:ℝ) by norm_num) (show 0≤(1/2:ℝ) by norm_num) (by norm_num)
  have Hinv := H.2.2 hx hy (show 0≤(1/2:ℝ) by norm_num) (show 0≤(1/2:ℝ) by norm_num) (by norm_num)
  simp only [smul_eq_mul] at Hlog Hinv
  have hmid : (1/2:ℝ)*x+(1/2:ℝ)*y=(x+y)/2 := by ring
  rw [hmid] at Hlog Hinv
  constructor
  · apply (Real.log_le_log_iff (Real.sqrt_pos.mpr (mul_pos (hp _) (hp _))) (hp _)).1
    rw [Real.log_sqrt (mul_nonneg (hp _).le (hp _).le),Real.log_mul (hp _).ne' (hp _).ne']
    linarith
  · let a := sig g x
    let b := sig g y
    let c := sig g ((x+y)/2)
    have ha : 0<a := hp _
    have hb : 0<b := hp _
    have hc : 0<c := hp _
    change 2*a*b/(a+b) ≤ c
    change c⁻¹ ≤ (1/2:ℝ)*a⁻¹+(1/2:ℝ)*b⁻¹ at Hinv
    have eq : (1/2:ℝ)*a⁻¹+(1/2:ℝ)*b⁻¹=(a+b)/(2*a*b) := by
      field_simp [ha.ne',hb.ne']; ring
    rw [eq] at Hinv
    have H' := (le_div_iff₀ (show 0<2*a*b by positivity)).1 Hinv
    have H'' := mul_le_mul_of_nonneg_left H' hc.le
    have hc' : c*c⁻¹=1 := mul_inv_cancel₀ hc.ne'
    rw [← mul_assoc,hc',one_mul] at H''
    apply (div_le_iff₀ (show 0<a+b by positivity)).2
    nlinarith
#print axioms solution
#print axioms source_means
end LeanMathProofs.Range0301_0350.N0348

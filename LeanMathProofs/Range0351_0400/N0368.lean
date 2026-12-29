import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Kusama, Nishizawa, Suzuki, Yuasa, JMI 19 (2025), 517–522,
Theorem 4, p.518, https://doi.org/10.7153/jmi-2025-19-32.
Comparison of the two explicit Ramanujan-type lower approximants.
Independent elementary proof via a logarithmic derivative and pi>3.14. -/
namespace LeanMathProofs.Range0351_0400.N0368
open Set

private theorem exp_fraction (x : ℝ) (hx : 0≤x) (hx' : x≤13/100) :
    (2-x)/(2+x) ≤ Real.exp (-x) := by
  let F : ℝ → ℝ := fun t => Real.log (2+t) - Real.log (2-t) - t
  have d (t : ℝ) (ht : t∈Icc (0:ℝ) (13/100)) :
      HasDerivAt F (t^2/((2+t)*(2-t))) t := by
    have h1 : 2+t≠0 := by linarith [ht.1]
    have h2 : 2-t≠0 := by linarith [ht.2]
    have D1 := ((Real.hasDerivAt_log h1).comp t ((hasDerivAt_id t).const_add 2))
    have D2 := ((Real.hasDerivAt_log h2).comp t ((hasDerivAt_id t).const_sub 2))
    have H := (D1.sub D2).sub (hasDerivAt_id t)
    convert H using 1
    simp
    field_simp [h1,h2]; ring
  have M : MonotoneOn F (Icc (0:ℝ) (13/100)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun t ht => (d t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (d t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have h : t ∈ Icc (0:ℝ) (13/100) := interior_subset ht
      rw [(d t h).deriv]
      exact div_nonneg (sq_nonneg _) (mul_nonneg (by linarith [h.1]) (by linarith [h.2]))
  have H := M (show (0:ℝ)∈Icc 0 (13/100) by norm_num) ⟨hx,hx'⟩ hx
  have F0 : F 0=0 := by simp [F]
  rw [F0] at H
  have h2 : 0<2-x := by linarith
  have h3 : 0<2+x := by linarith
  apply (Real.log_le_iff_le_exp (div_pos h2 h3)).1
  rw [Real.log_div h2.ne' h3.ne']
  dsimp [F] at H
  linarith

theorem solution (x : ℝ) (hx : 0<x) (hx' : x≤13/100) :
    1/x - 2*Real.exp (-x)/(x*(x+2)) < 1/(x+6/Real.pi^2) := by
  have hp := Real.pi_gt_d2
  have ppos := Real.pi_pos
  have e := exp_fraction x hx.le hx'
  have hx2 : 0 < x+2 := by positivity
  have D : 0 < x*(x+2) := by positivity
  have H1 : 1/x-2*Real.exp (-x)/(x*(x+2)) ≤ (x+6)/(x+2)^2 := by
    have H := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left e (by norm_num : 0≤(2:ℝ))) D.le
    have eq : 1/x - 2*((2-x)/(2+x))/(x*(x+2)) = (x+6)/(x+2)^2 := by
      field_simp [hx.ne',hx2.ne',show 2+x≠0 by linarith]; ring
    linarith
  apply H1.trans_lt
  have hpi2 : (3.14:ℝ)^2 < Real.pi^2 := by nlinarith [sq_nonneg (Real.pi-3.14)]
  have hA : 0 < 6/Real.pi^2 := by positivity
  have hB : 6/Real.pi^2 < (6/(3.14:ℝ)^2) := by
    exact div_lt_div_of_pos_left (by norm_num) (by positivity) hpi2
  apply (div_lt_div_iff₀ (sq_pos_of_pos hx2) (by positivity : 0<x+6/Real.pi^2)).2
  have hC := mul_lt_mul_of_pos_left hB (show 0<x+6 by positivity)
  nlinarith [mul_nonneg (show 0≤(2+6/(3.14:ℝ)^2) by positivity) (sub_nonneg.mpr hx')]
#print axioms solution
end LeanMathProofs.Range0351_0400.N0368

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
/- Phung–Huy MIA28 (2025), Lemma2.6 p629,
 DOI 10.7153/mia-2025-28-38. Exact logarithmic auxiliary sign
 needed for the Kantorovich-refined Young inequality. -/
namespace LeanMathProofs.Range1151_1200.N1152
open Real Set
noncomputable def ψ (x:ℝ):ℝ:=x*(log x)^2-2*x*log x+2*x-2
private theorem derivative (x:ℝ) (hx:0<x):HasDerivAt ψ ((log x)^2) x:=by
  have L:=hasDerivAt_log hx.ne'
  have X:=hasDerivAt_id x
  have H:=(((X.mul (L.pow 2)).sub (((hasDerivAt_const x (2:ℝ)).mul X).mul L)).add ((hasDerivAt_const x (2:ℝ)).mul X)).sub (hasDerivAt_const x (2:ℝ))
  convert H using 1
  norm_num
  field_simp
  ring
private theorem increasing (a b:ℝ) (ha:0<a) (hs: b≤1∨1≤a):StrictMonoOn ψ (Icc a b):=by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · intro x hx
    exact (derivative x (ha.trans_le hx.1)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(derivative x (ha.trans hx.1)).deriv]
    rcases hs with h|h
    · have H:=log_neg (ha.trans hx.1) (hx.2.trans_le h)
      exact sq_pos_of_ne_zero H.ne
    · have H:=log_pos (h.trans_lt hx.1)
      exact sq_pos_of_ne_zero H.ne'
theorem solution (x y:ℝ) (hx:0<x) (hx1:x<1) (hy:1<y):
    ψ x<0 ∧ 0<ψ y :=by
  have h0:ψ 1=0:=by norm_num [ψ]
  constructor
  · have H:=increasing x 1 hx (Or.inl le_rfl) (left_mem_Icc.mpr hx1.le) (right_mem_Icc.mpr hx1.le) hx1
    simpa [h0] using H
  · have H:=increasing 1 y zero_lt_one (Or.inr le_rfl) (left_mem_Icc.mpr hy.le) (right_mem_Icc.mpr hy.le) hy
    simpa [h0] using H
#print axioms solution
end LeanMathProofs.Range1151_1200.N1152

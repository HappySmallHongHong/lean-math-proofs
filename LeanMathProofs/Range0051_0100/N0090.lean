import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-! C. Chesneau (2026), JCSAM 8(2), 201–205, Theorem 2.1.
https://doi.org/10.37418/jcsam.8.2.2
https://www.research-publication.com/jcsam/uploads/papers/vol-08/iss-02/JCSAM-2026-N02-02.pdf
-/
namespace LeanMathProofs.Range0051_0100.N0090
private theorem tangent (a s d : ℝ) (hs : 0<s) (hd : 0<d) (he : d=s-a) :
    9*a/(4*s)-1/4 ≤ a/d := by
  have hi : a/d-(9*a/(4*s)-1/4) = (3*a-s)^2/(4*s*d) := by
    field_simp [ne_of_gt hs,ne_of_gt hd]
    rw [he]
    ring
  have hn : 0≤(3*a-s)^2/(4*s*d) := by positivity
  linarith

private theorem nesbitt (a b c : ℝ) (ha : 0≤a) (hb : 0<b) (hc : 0<c) :
    3/2 ≤ a/(b+c)+b/(c+a)+c/(a+b) := by
  have hs : 0<a+b+c := by positivity
  have h1 := tangent a (a+b+c) (b+c) hs (by positivity) (by ring)
  have h2 := tangent b (a+b+c) (c+a) hs (by positivity) (by ring)
  have h3 := tangent c (a+b+c) (a+b) hs (by positivity) (by ring)
  have hsum : (9*a/(4*(a+b+c))-1/4)+(9*b/(4*(a+b+c))-1/4)+(9*c/(4*(a+b+c))-1/4)=3/2 := by
    field_simp [ne_of_gt hs]
    ring
  linarith
theorem solution (b c x : ℝ) (hb : 0<b) (hc : 0<c) (hx : 0≤x) :
    Real.exp (3/2*x-x^2/(2*(b+c))) ≤ (1+x/c)^b*(1+x/b)^c := by
  let F : ℝ → ℝ := fun u => u^2/(2*(b+c))+b*Real.log (u+c)+c*Real.log (u+b)-3/2*u
  let G : ℝ → ℝ := fun u => u/(b+c)+b/(u+c)+c/(u+b)-3/2
  have hd (u : ℝ) (hu : 0≤u) : HasDerivAt F (G u) u := by
    have h1 := (hasDerivAt_pow 2 u).div_const (2*(b+c))
    have h2 := ((hasDerivAt_id u).add_const c).log (ne_of_gt (show 0<u+c by positivity))
    have h3 := ((hasDerivAt_id u).add_const b).log (ne_of_gt (show 0<u+b by positivity))
    have h4 := (hasDerivAt_id u).const_mul (3/2:ℝ)
    have h := ((h1.add (h2.const_mul b)).add (h3.const_mul c)).sub h4
    convert h using 1
    simp [G]
    field_simp [ne_of_gt (show 0<b+c by positivity),ne_of_gt (show 0<u+b by positivity),ne_of_gt (show 0<u+c by positivity)]
    ring
  have hmo : MonotoneOn F (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := G) (convex_Ici _) ?_ ?_ ?_
    · intro u hu
      exact (hd u hu).continuousAt.continuousWithinAt
    · intro u hu
      have hu' : 0≤u := interior_subset hu
      exact (hd u hu').hasDerivWithinAt
    · intro u hu
      have hu' : 0≤u := interior_subset hu
      have hn := nesbitt u b c hu' hb hc
      unfold G
      rw [add_comm u c] 
      linarith
  have h := hmo (show (0:ℝ)∈Set.Ici 0 by simp) hx hx
  dsimp [F] at h
  norm_num at h
  have hbc : 0<1+x/c := by positivity
  have hcb : 0<1+x/b := by positivity
  have he1 : 1+x/c=(x+c)/c := by field_simp [ne_of_gt hc]; ring
  have he2 : 1+x/b=(x+b)/b := by field_simp [ne_of_gt hb]; ring
  have hlog1 : Real.log (1+x/c)=Real.log (x+c)-Real.log c := by
    rw [he1,Real.log_div (ne_of_gt (show 0<x+c by positivity)) (ne_of_gt hc)]
  have hlog2 : Real.log (1+x/b)=Real.log (x+b)-Real.log b := by
    rw [he2,Real.log_div (ne_of_gt (show 0<x+b by positivity)) (ne_of_gt hb)]
  rw [Real.rpow_def_of_pos hbc,Real.rpow_def_of_pos hcb,← Real.exp_add,Real.exp_le_exp]
  rw [hlog1,hlog2]
  linarith
#print axioms solution
end LeanMathProofs.Range0051_0100.N0090

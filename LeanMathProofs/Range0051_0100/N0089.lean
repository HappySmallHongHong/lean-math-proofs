import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
/-! C. Chesneau (2026), JCSAM 8(2), 201–205, Theorem 2.2.
https://doi.org/10.37418/jcsam.8.2.2
https://www.research-publication.com/jcsam/uploads/papers/vol-08/iss-02/JCSAM-2026-N02-02.pdf
-/
namespace LeanMathProofs.Range0051_0100.N0089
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
    3/2*x-x^3/(3*(b+c)) ≤
    b/Real.sqrt c*Real.arctan (x/Real.sqrt c)+c/Real.sqrt b*Real.arctan (x/Real.sqrt b) := by
  let F : ℝ → ℝ := fun u => u^3/(3*(b+c))+b/Real.sqrt c*Real.arctan (u/Real.sqrt c)+
    c/Real.sqrt b*Real.arctan (u/Real.sqrt b)-3/2*u
  let G : ℝ → ℝ := fun u => u^2/(b+c)+b/(u^2+c)+c/(u^2+b)-3/2
  have hbs := Real.sqrt_pos.2 hb
  have hcs := Real.sqrt_pos.2 hc
  have hbs2 := Real.sq_sqrt hb.le
  have hcs2 := Real.sq_sqrt hc.le
  have hd (u : ℝ) : HasDerivAt F (G u) u := by
    have h1 := (hasDerivAt_pow 3 u).div_const (3*(b+c))
    have h2 := ((hasDerivAt_id u).div_const (Real.sqrt c)).arctan
    have h3 := ((hasDerivAt_id u).div_const (Real.sqrt b)).arctan
    have h4 := (hasDerivAt_id u).const_mul (3/2:ℝ)
    have h := ((h1.add (h2.const_mul (b/Real.sqrt c))).add (h3.const_mul (c/Real.sqrt b))).sub h4
    convert h using 1
    simp [G]
    have hu1 : 0<u^2+c := by positivity
    have hu2 : 0<u^2+b := by positivity
    have hu3 : 0<1+(u/Real.sqrt c)^2 := by positivity
    have hu4 : 0<1+(u/Real.sqrt b)^2 := by positivity
    have hC : 1+(u/Real.sqrt c)^2 = (u^2+c)/c := by
      rw [div_pow,hcs2]
      field_simp [ne_of_gt hc]
      ring
    have hB : 1+(u/Real.sqrt b)^2 = (u^2+b)/b := by
      rw [div_pow,hbs2]
      field_simp [ne_of_gt hb]
      ring
    rw [hC,hB]
    field_simp [ne_of_gt hb,ne_of_gt hc,ne_of_gt hbs,ne_of_gt hcs,ne_of_gt hu1,ne_of_gt hu2,
      ne_of_gt (show 0<b+c by positivity)]
    ring_nf
    rw [hbs2,hcs2]
    ring
  have hmo : MonotoneOn F (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := G) (convex_Ici _) ?_ ?_ ?_
    · intro u _
      exact (hd u).continuousAt.continuousWithinAt
    · intro u _
      exact (hd u).hasDerivWithinAt
    · intro u _
      have hn := nesbitt (u^2) b c (sq_nonneg _) hb hc
      unfold G
      rw [add_comm (u^2) c]
      linarith
  have h := hmo (show (0:ℝ)∈Set.Ici 0 by simp) hx hx
  dsimp [F] at h
  norm_num at h
  linarith
#print axioms solution
end LeanMathProofs.Range0051_0100.N0089

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Christophe Chesneau, JCSAM 8(2) (2026), pp.217–223, DOI 10.37418/jcsam.8.2.5.
Theorem 2.3.
https://www.research-publication.com/jcsam/uploads/papers/vol-08/iss-02/JCSAM-2026-N02-05.pdf
-/
namespace LeanMathProofs.Range0001_0050.N0034

private theorem step (a b c k : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hk : 0<k) :
    2*a^2/(2*k+1)-(a^2+k*(a*b+b*c))/(2*k+1)^2 ≤ a^4/(a^2+k*(a*b+b*c)) := by
  have hK : 0<2*k+1 := by positivity
  have hD : 0<a^2+k*(a*b+b*c) := by positivity
  have hgap : a^4/(a^2+k*(a*b+b*c)) - (2*a^2/(2*k+1)-(a^2+k*(a*b+b*c))/(2*k+1)^2) =
      ((2*k+1)*a^2-(a^2+k*(a*b+b*c)))^2/((2*k+1)^2*(a^2+k*(a*b+b*c))) := by
    field_simp [ne_of_gt hD,ne_of_gt hK]
    ring
  have hn : 0 ≤ ((2*k+1)*a^2-(a^2+k*(a*b+b*c)))^2/((2*k+1)^2*(a^2+k*(a*b+b*c))) := by positivity
  rw [← hgap] at hn
  linarith

theorem solution (a b c k : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hk : 0<k) :
    (a^2+b^2+c^2)/(2*k+1) ≤
      a^4/(a^2+k*(a*b+b*c))+b^4/(b^2+k*(b*c+c*a))+c^4/(c^2+k*(c*a+a*b)) := by
  have hK : 0<2*k+1 := by positivity
  have h1 := step a b c k ha hb hc hk
  have h2 := step b c a k hb hc ha hk
  have h3 := step c a b k hc ha hb hk
  have hs : 0≤a^2+b^2+c^2-a*b-b*c-c*a := by
    nlinarith [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (c-a)]
  have hden : 0≤(2*k+1)*(a^2+b^2+c^2)-((a^2+k*(a*b+b*c))+(b^2+k*(b*c+c*a))+(c^2+k*(c*a+a*b))) := by
    have hp := mul_nonneg (show 0≤2*k by positivity) hs
    nlinarith only [hp]
  have hi : (2*a^2/(2*k+1)-(a^2+k*(a*b+b*c))/(2*k+1)^2)+(2*b^2/(2*k+1)-(b^2+k*(b*c+c*a))/(2*k+1)^2)+(2*c^2/(2*k+1)-(c^2+k*(c*a+a*b))/(2*k+1)^2) -
      (a^2+b^2+c^2)/(2*k+1) =
      ((2*k+1)*(a^2+b^2+c^2)-((a^2+k*(a*b+b*c))+(b^2+k*(b*c+c*a))+(c^2+k*(c*a+a*b))))/(2*k+1)^2 := by
    field_simp [ne_of_gt hK]
    ring
  have hn := div_nonneg hden (sq_nonneg (2*k+1))
  rw [← hi] at hn
  linarith

#print axioms solution
end LeanMathProofs.Range0001_0050.N0034

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-! C. Chesneau (2026), JCSAM 8(2), Theorem 3.1.
https://www.research-publication.com/jcsam/uploads/papers/vol-08/iss-02/JCSAM-2026-N02-05.pdf
-/
namespace LeanMathProofs.Range0051_0100.N0091
private theorem step (a d s : ℝ) (hd : 0<d) (hs : 0<s) :
    a/s-d/(4*s^2) ≤ a^2/d := by
  have hgap : a^2/d-(a/s-d/(4*s^2)) = (2*s*a-d)^2/(4*s^2*d) := by
    field_simp [ne_of_gt hd, ne_of_gt hs]
    ring
  have hn : 0≤(2*s*a-d)^2/(4*s^2*d) := by positivity
  linarith

theorem solution (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    1/2 ≤ a^2/(a*b+3*b*c+2*c*a)+b^2/(b*c+3*c*a+2*a*b)+c^2/(c*a+3*a*b+2*b*c) := by
  have hs : 0<a+b+c := by positivity
  have h1 := step a (a*b+3*b*c+2*c*a) (a+b+c) (by positivity) hs
  have h2 := step b (b*c+3*c*a+2*a*b) (a+b+c) (by positivity) hs
  have h3 := step c (c*a+3*a*b+2*b*c) (a+b+c) (by positivity) hs
  have hQ : 0≤(a+b+c)^2-3*(a*b+b*c+c*a) := by
    nlinarith [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (c-a)]
  have hi : (a/(a+b+c)-(a*b+3*b*c+2*c*a)/(4*(a+b+c)^2))+
      (b/(a+b+c)-(b*c+3*c*a+2*a*b)/(4*(a+b+c)^2))+
      (c/(a+b+c)-(c*a+3*a*b+2*b*c)/(4*(a+b+c)^2))-1/2 =
      ((a+b+c)^2-3*(a*b+b*c+c*a))/(2*(a+b+c)^2) := by
    field_simp [ne_of_gt hs]
    ring
  have hn : 0≤((a+b+c)^2-3*(a*b+b*c+c*a))/(2*(a+b+c)^2) := by positivity
  linarith
#print axioms solution
end LeanMathProofs.Range0051_0100.N0091

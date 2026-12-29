import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Christophe Chesneau, JCSAM 8(2) (2026), pp.207–212, DOI 10.37418/jcsam.8.2.3.
LeanMathProofs.Range0001_0050.N0029. Exact full parameter range.
https://www.research-publication.com/jcsam/uploads/papers/vol-08/iss-02/JCSAM-2026-N02-03.pdf
Theorem 2.2.
-/
namespace LeanMathProofs.Range0001_0050.N0029

private theorem step (a b t : ℝ) (ha : 0<a) (hb : 0<b) (ht : -2<t) :
    a-(a+b)/(t+2) ≤ (a^3+a^2*b*t+a^2*b+a*b^2*t-b^3)/(a^2+a*b*t+2*a*b+b^2*t+2*b^2) := by
  have ht' : 0<t+2 := by linarith
  have hD : 0<a^2+a*b*t+2*a*b+b^2*t+2*b^2 := by
    have hp := mul_pos (mul_pos hb (show 0<a+b by positivity)) ht'
    nlinarith [sq_nonneg a]
  have hgap : (a^3+a^2*b*t+a^2*b+a*b^2*t-b^3)/(a^2+a*b*t+2*a*b+b^2*t+2*b^2) - (a-(a+b)/(t+2)) =
      (a+b)*(a)^2/((t+2)*(a^2+a*b*t+2*a*b+b^2*t+2*b^2)) := by
    field_simp [ne_of_gt hD,ne_of_gt ht']
    ring
  have hnonneg : 0 ≤ (a+b)*(a)^2/((t+2)*(a^2+a*b*t+2*a*b+b^2*t+2*b^2)) := by positivity
  rw [← hgap] at hnonneg
  linarith

theorem solution (a b c t : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (ht : -2<t) :
    t/(t+2)*(a+b+c) ≤
      (a^3+a^2*b*t+a^2*b+a*b^2*t-b^3)/(a^2+a*b*t+2*a*b+b^2*t+2*b^2)+(b^3+b^2*c*t+b^2*c+b*c^2*t-c^3)/(b^2+b*c*t+2*b*c+c^2*t+2*c^2)+(c^3+c^2*a*t+c^2*a+c*a^2*t-a^3)/(c^2+c*a*t+2*c*a+a^2*t+2*a^2) := by
  have ht' : 0<t+2 := by linarith
  have h1 := step a b t ha hb ht
  have h2 := step b c t hb hc ht
  have h3 := step c a t hc ha ht
  have hi : (a-(a+b)/(t+2))+(b-(b+c)/(t+2))+(c-(c+a)/(t+2)) =
      t/(t+2)*(a+b+c) := by
    field_simp [ne_of_gt ht']
    ring
  linarith

#print axioms solution
end LeanMathProofs.Range0001_0050.N0029

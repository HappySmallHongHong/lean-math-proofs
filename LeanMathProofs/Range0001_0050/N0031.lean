import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Christophe Chesneau, JCSAM 8(2) (2026), pp.207–212, DOI 10.37418/jcsam.8.2.3.
LeanMathProofs.Range0001_0050.N0031. Exact full parameter range.
https://www.research-publication.com/jcsam/uploads/papers/vol-08/iss-02/JCSAM-2026-N02-03.pdf
The conjecture on p.211 (not assumed as a theorem).
-/
namespace LeanMathProofs.Range0001_0050.N0031

private theorem step (a b t : ℝ) (ha : 0<a) (hb : 0<b) (ht : -2<t) :
    a+b-a/(t+2) ≤ (a^3+a^2*b*t+a*b^2*t+a*b^2+b^3)/(a^2+a*b*t+b^2) := by
  have ht' : 0<t+2 := by linarith
  have hD : 0<a^2+a*b*t+b^2 := by
    have hp := mul_pos (mul_pos ha hb) ht'
    nlinarith [sq_nonneg (a-b)]
  have hgap : (a^3+a^2*b*t+a*b^2*t+a*b^2+b^3)/(a^2+a*b*t+b^2) - (a+b-a/(t+2)) =
      (a)*(a-b)^2/((t+2)*(a^2+a*b*t+b^2)) := by
    field_simp [ne_of_gt hD,ne_of_gt ht']
    ring
  have hnonneg : 0 ≤ (a)*(a-b)^2/((t+2)*(a^2+a*b*t+b^2)) := by positivity
  rw [← hgap] at hnonneg
  linarith

theorem solution (a b c t : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (ht : -2<t) :
    (2*t+3)/(t+2)*(a+b+c) ≤
      (a^3+a^2*b*t+a*b^2*t+a*b^2+b^3)/(a^2+a*b*t+b^2)+(b^3+b^2*c*t+b*c^2*t+b*c^2+c^3)/(b^2+b*c*t+c^2)+(c^3+c^2*a*t+c*a^2*t+c*a^2+a^3)/(c^2+c*a*t+a^2) := by
  have ht' : 0<t+2 := by linarith
  have h1 := step a b t ha hb ht
  have h2 := step b c t hb hc ht
  have h3 := step c a t hc ha ht
  have hi : (a+b-a/(t+2))+(b+c-b/(t+2))+(c+a-c/(t+2)) =
      (2*t+3)/(t+2)*(a+b+c) := by
    field_simp [ne_of_gt ht']
    ring
  linarith

#print axioms solution
end LeanMathProofs.Range0001_0050.N0031

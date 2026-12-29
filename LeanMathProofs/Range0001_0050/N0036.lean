import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Christophe Chesneau, JCSAM 8(2) (2026), DOI 10.37418/jcsam.8.2.8, theorem 2.3.
https://www.research-publication.com/jcsam/uploads/papers/vol-08/iss-02/JCSAM-2026-N02-08.pdf
-/
namespace LeanMathProofs.Range0001_0050.N0036

private theorem step (a b k l : ℝ) (ha : 0<a) (hb : 0<b) (hk : 0≤k) (hl : 0≤l) :
    a-(k*a+l*b)/(k+2) ≤ (a*(2*a^2+a*b*(2-l)+b^2*(1-l)))/((2+k)*a*(a+b)+b^2) := by
  have hk' : 0<k+2 := by linarith
  have hD : 0<(2+k)*a*(a+b)+b^2 := by positivity
  have hgap : (a*(2*a^2+a*b*(2-l)+b^2*(1-l)))/((2+k)*a*(a+b)+b^2) - (a-(k*a+l*b)/(k+2)) =
      (k*a+l*b)*(b)^2/((k+2)*((2+k)*a*(a+b)+b^2)) := by
    field_simp [ne_of_gt hD,ne_of_gt hk']
    ring
  have hnonneg : 0 ≤ (k*a+l*b)*(b)^2/((k+2)*((2+k)*a*(a+b)+b^2)) := by positivity
  rw [← hgap] at hnonneg
  linarith

theorem solution (a b c k l : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hk : 0≤k) (hl : 0≤l) :
    (2-l)/(2+k)*(a+b+c) ≤
      (a*(2*a^2+a*b*(2-l)+b^2*(1-l)))/((2+k)*a*(a+b)+b^2)+(b*(2*b^2+b*c*(2-l)+c^2*(1-l)))/((2+k)*b*(b+c)+c^2)+(c*(2*c^2+c*a*(2-l)+a^2*(1-l)))/((2+k)*c*(c+a)+a^2) := by
  have hk' : 0<k+2 := by linarith
  have h1 := step a b k l ha hb hk hl
  have h2 := step b c k l hb hc hk hl
  have h3 := step c a k l hc ha hk hl
  have hi : (a-(k*a+l*b)/(k+2))+(b-(k*b+l*c)/(k+2))+(c-(k*c+l*a)/(k+2)) =
      (2-l)/(2+k)*(a+b+c) := by
    have hk'' : 0<2+k := by linarith
    field_simp [ne_of_gt hk',ne_of_gt hk'']
    ring
  linarith

#print axioms solution
end LeanMathProofs.Range0001_0050.N0036

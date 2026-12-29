import Mathlib.Data.Real.Basic
import Mathlib.Tactic
namespace LeanMathProofs.Range0701_0750.N0713
def f (b c x : ℝ) := x^2+b*x+c
def g (d e x : ℝ) := -x^2+d*x+e
/-- Intersection of each vertex with both parabolas. -/
theorem solution (b c d e : ℝ)
    (hp : f b c (-b/2)=g d e (-b/2))
    (hq : f b c (d/2)=g d e (d/2))
    (hne : (-b/2,f b c (-b/2)) ≠ (d/2,g d e (d/2))) :
    2*(e-c)=b*d ∧
    (∀ m k : ℝ,
      (f b c (-b/2)=m*(-b/2)+k ∧ g d e (d/2)=m*(d/2)+k) ↔
      m=(b+d)/2 ∧ k=(c+e)/2) := by
  have hne' : -b/2 ≠ d/2 := by
    intro he
    apply hne
    exact Prod.ext he (by rw [he,hq])
  unfold f g at hp hq
  have he : 2*(e-c)=b*d := by nlinarith only [hp]
  have hp' : f b c (-b/2)=((b+d)/2)*(-b/2)+(c+e)/2 := by unfold f; nlinarith only [he]
  have hq' : g d e (d/2)=((b+d)/2)*(d/2)+(c+e)/2 := by unfold g; nlinarith only [he]
  refine ⟨he,?_⟩
  intro m k
  constructor
  · rintro ⟨h1,h2⟩
    rw [hp'] at h1
    rw [hq'] at h2
    have hfac : (m-(b+d)/2)*(b+d)=0 := by nlinarith only [h1,h2]
    have hm : m-(b+d)/2=0 := (mul_eq_zero.mp hfac).resolve_right (by intro hz; apply hne'; linarith)
    have hm' : m=(b+d)/2 := by linarith
    exact ⟨hm',by rw [hm'] at h1; linarith⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨hp',hq'⟩
#print axioms solution
end LeanMathProofs.Range0701_0750.N0713

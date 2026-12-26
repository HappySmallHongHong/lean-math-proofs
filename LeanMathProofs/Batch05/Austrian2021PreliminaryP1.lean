import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace Lean60.Batch05.Austrian2021PreliminaryP1
private theorem term_bound (t k : ℝ) (ht : 0<t) (hk : 0<k) :
    t/(k*t+1)≤(k*t+1)/(4*k) ∧
    (t/(k*t+1)=(k*t+1)/(4*k) ↔ k*t=1) := by
  have hp : 0<k*t+1 := by positivity
  have hq : 0<4*k := by positivity
  constructor
  · rw [div_le_div_iff₀ hp hq]
    nlinarith [sq_nonneg (k*t-1)]
  · rw [div_eq_div_iff hp.ne' hq.ne']
    constructor
    · intro h
      have hsq : (k*t-1)^2=0 := by nlinarith
      exact sub_eq_zero.mp (pow_eq_zero hsq)
    · intro h
      nlinarith [sq_nonneg (k*t-1)]
theorem austrian2021_preliminary_p1 (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (hs : a+b+c=1) :
    a/(2*a+1)+b/(3*b+1)+c/(6*c+1)≤1/2 ∧
    (a/(2*a+1)+b/(3*b+1)+c/(6*c+1)=1/2 ↔ a=1/2∧b=1/3∧c=1/6) := by
  obtain ⟨h1,h1eq⟩ := term_bound a 2 ha (by norm_num)
  obtain ⟨h2,h2eq⟩ := term_bound b 3 hb (by norm_num)
  obtain ⟨h3,h3eq⟩ := term_bound c 6 hc (by norm_num)
  norm_num at h1 h1eq h2 h2eq h3 h3eq
  refine ⟨by linarith,?_⟩
  constructor
  · intro h
    have he1 : a/(2*a+1)=(2*a+1)/8 := by linarith
    have he2 : b/(3*b+1)=(3*b+1)/12 := by linarith
    have he3 : c/(6*c+1)=(6*c+1)/24 := by linarith
    have hA := h1eq.mp he1
    have hB := h2eq.mp he2
    have hC := h3eq.mp he3
    exact ⟨by linarith,by linarith,by linarith⟩
  · rintro ⟨rfl,rfl,rfl⟩
    norm_num
#print axioms austrian2021_preliminary_p1
end Lean60.Batch05.Austrian2021PreliminaryP1

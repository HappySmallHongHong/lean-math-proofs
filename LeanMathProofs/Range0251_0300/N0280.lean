import Mathlib.Tactic
namespace LeanMathProofs.Range0251_0300.N0280
theorem solution (m p : ℝ)
    (h : ∃ r s : ℝ, 0<r ∧ 0<s ∧ r≠s ∧ r^2+m*r+p=0 ∧ s^2+m*s+p=0) :
    ∃ u v : ℝ, 0<u ∧ 0<v ∧ u≠v ∧ u^2-(m^2-2*p)*u+p^2=0 ∧ v^2-(m^2-2*p)*v+p^2=0 := by
  obtain ⟨r,s,hr,hs,hne,h1,h2⟩ := h
  have hd : (r-s)*(r+s+m)=0 := by nlinarith
  have hm : m= -(r+s) := by
    rcases mul_eq_zero.mp hd with hd|hd
    · exact False.elim (hne (sub_eq_zero.mp hd))
    · linarith
  have hp : p=r*s := by rw [hm] at h1; nlinarith
  refine ⟨r^2,s^2,by positivity,by positivity,?_,?_,?_⟩
  · intro he
    have hh : (r-s)*(r+s)=0 := by nlinarith
    rcases mul_eq_zero.mp hh with hh|hh
    · exact hne (sub_eq_zero.mp hh)
    · linarith
  · rw [hm,hp]; ring
  · rw [hm,hp]; ring
#print axioms solution
end LeanMathProofs.Range0251_0300.N0280

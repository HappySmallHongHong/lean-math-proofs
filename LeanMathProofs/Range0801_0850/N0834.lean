import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! CEMC Fryer 2018 Q3(d). The coordinate triangle's vertices are the
two axis intercepts and the common intersection of the two specified lines.
Area is half the base length times the height. -/
namespace LeanMathProofs.Range0801_0850.N0834
theorem intercepts (m a b c d : ℝ) (hm : 0<m)
    (ha : m*a-m^2=0) (hb : 2*m*b-m^2=0)
    (hc : d=m*c-m^2) (hd : d=2*m*c-m^2) :
    a=m ∧ b=m/2 ∧ c=0 ∧ d= -m^2 := by
  have h1 : m*(a-m)=0 := by nlinarith
  have h2 : m*(2*b-m)=0 := by nlinarith
  have h3 : m*c=0 := by linarith
  exact ⟨by linarith [(mul_eq_zero.mp h1).resolve_left (ne_of_gt hm)],
    by linarith [(mul_eq_zero.mp h2).resolve_left (ne_of_gt hm)],
    (mul_eq_zero.mp h3).resolve_left (ne_of_gt hm),
    by rw [(mul_eq_zero.mp h3).resolve_left (ne_of_gt hm)] at hc; simpa using hc⟩

theorem answer (m : ℝ) (hm : 0<m) :
    (∃ a b c d : ℝ, m*a-m^2=0 ∧ 2*m*b-m^2=0 ∧
      d=m*c-m^2 ∧ d=2*m*c-m^2 ∧ b<a ∧ d<0 ∧
      (a-b)*(-d)/2=54/125) ↔ m=6/5 := by
  constructor
  · rintro ⟨a,b,c,d,ha,hb,hc,hd,_,_,harea⟩
    obtain ⟨ha',hb',hc',hd'⟩ := intercepts m a b c d hm ha hb hc hd
    rw [ha',hb',hd'] at harea
    have he : (m-6/5)*(m^2+(6/5)*m+36/25)=0 := by nlinarith
    have hp : 0<m^2+(6/5)*m+36/25 := by nlinarith [sq_nonneg m]
    linarith [(mul_eq_zero.mp he).resolve_right (ne_of_gt hp)]
  · rintro rfl
    refine ⟨6/5,3/5,0,-36/25,?_⟩
    norm_num
#print axioms intercepts
#print axioms answer
end LeanMathProofs.Range0801_0850.N0834

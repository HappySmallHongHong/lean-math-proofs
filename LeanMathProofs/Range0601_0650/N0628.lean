import Mathlib.Tactic
namespace LeanMathProofs.Range0601_0650.N0628
def f (p q x : ℤ) := x^3-p*x^2+q*x
def g (p q x : ℤ) := 3*x^2-2*p*x+q
lemma two_nonzero (p q : ℤ) (h : ∃ a b c : ℤ, a≠b ∧ a≠c ∧ b≠c ∧
    f p q a=0 ∧ f p q b=0 ∧ f p q c=0) :
    ∃ a b : ℤ, a≠b ∧ a≠0 ∧ b≠0 ∧ a^2-p*a+q=0 ∧ b^2-p*b+q=0 := by
  obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩ := h
  have aux : ∀ t, t≠0 → f p q t=0 → t^2-p*t+q=0 := by
    intro t ht hh
    have hmul : t*(t^2-p*t+q)=0 := by unfold f at hh; nlinarith only [hh]
    exact (mul_eq_zero.mp hmul).resolve_left ht
  by_cases hA : a=0
  · exact ⟨b,c,hbc,by omega,by omega,aux b (by omega) hb,aux c (by omega) hc⟩
  by_cases hB : b=0
  · exact ⟨a,c,hac,hA,by omega,aux a hA ha,aux c (by omega) hc⟩
  exact ⟨a,b,hab,hA,hB,aux a hA ha,aux b hB hb⟩
theorem solution (p q : ℤ) (_hp : 0<p) (_hq : 0<q)
    (hf : ∃ a b c : ℤ, a≠b ∧ a≠c ∧ b≠c ∧ f p q a=0 ∧ f p q b=0 ∧ f p q c=0)
    (hg : ∃ r s : ℤ, r≠s ∧ g p q r=0 ∧ g p q s=0) :
    3∣p ∧ 9∣q ∧ (∃ t : ℤ, 0<t ∧ p^2-3*q=t^2) ∧
      (∃ t : ℤ, 0<t ∧ p^2-4*q=t^2) := by
  obtain ⟨a,b,hab,_,_,ha,hb⟩ := two_nonzero p q hf
  obtain ⟨r,s,hrs,hr,hs⟩ := hg
  unfold g at hr hs
  have hpab : a+b=p := by
    have hmul : (a-b)*(a+b-p)=0 := by nlinarith only [ha,hb]
    have hz := (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hab)
    omega
  have hqab : a*b=q := by nlinarith [congrArg (fun z : ℤ => a*z) hpab]
  have hprs : 3*(r+s)=2*p := by
    have hmul : (r-s)*(3*(r+s)-2*p)=0 := by nlinarith only [hr,hs]
    have hz := (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hrs)
    omega
  have hqrs : q=3*r*s := by nlinarith [congrArg (fun z : ℤ => r*z) hprs]
  have hp3 : 3∣p := by omega
  have hq3 : 3∣q := by use r*s; rw [hqrs]; ring
  have hm : (a*b)%3=0 := by rw [hqab]; omega
  rw [Int.mul_emod] at hm
  have hab3 : a%3=0 ∧ b%3=0 := by
    have hs3 : (a+b)%3=0 := by rw [hpab]; omega
    rw [Int.add_emod] at hs3
    have ha0 : 0≤a%3 := Int.emod_nonneg _ (by decide)
    have hb0 : 0≤b%3 := Int.emod_nonneg _ (by decide)
    have ha3 : a%3<3 := Int.emod_lt_of_pos _ (by decide)
    have hb3 : b%3<3 := Int.emod_lt_of_pos _ (by decide)
    interval_cases hA : a%3 <;> interval_cases hB : b%3 <;> norm_num at hm hs3 ⊢
  have hq9 : 9∣q := by
    obtain ⟨u,hu⟩ : 3∣a := by omega
    obtain ⟨v,hv⟩ : 3∣b := by omega
    use u*v
    rw [← hqab,hu,hv]
    ring
  refine ⟨hp3,hq9,?_,?_⟩
  · have hh : p^2-3*q=(3*r-p)^2 := by nlinarith only [hr]
    have hne : 3*r-p≠0 := by omega
    refine ⟨|3*r-p|,abs_pos.mpr hne,?_⟩
    rw [sq_abs,hh]
  · have hh : p^2-4*q=(a-b)^2 := by nlinarith [congrArg (fun z : ℤ => z^2) hpab,hqab]
    exact ⟨|a-b|,abs_pos.mpr (sub_ne_zero.mpr hab),by rw [sq_abs,hh]⟩
#print axioms solution
end LeanMathProofs.Range0601_0650.N0628

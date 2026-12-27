import Mathlib.Tactic
namespace Batch24.GeneratingFunctionIntegerOrbit
-- JIS 28 (2025), Article 25.8.3, Lemma 6; homogeneous rational evaluation invariance.
def A (a b p r s : ℤ) : ℚ := ((a:ℚ)*s^2-a*p*r*s+b*r*s)/(s^2-p*r*s-r^2)
def den (p r s : ℤ) := s^2-p*r*s-r^2
private theorem eval_integer (a b p r s : ℤ) (h : den p r s∣b*s+a*r) (hne : den p r s≠0) :
    ∃ k:ℤ,A a b p r s=k := by
  obtain ⟨k,hk⟩:=h
  unfold den at hk hne
  have hnq : ((s:ℚ)^2-p*r*s-r^2)≠0 := by exact_mod_cast hne
  have hkq : (b:ℚ)*s+a*r=((s:ℚ)^2-p*r*s-r^2)*k := by exact_mod_cast hk
  refine ⟨a+r*k,?_⟩
  unfold A
  push_cast
  apply (div_eq_iff hnq).2
  linear_combination (r:ℚ)*hkq
theorem solution (a b p r s : ℤ) (h : den p r s∣b*s+a*r) (hne : den p r s≠0)
    (hco : IsCoprime s (den p r s)) :
    (∃ k:ℤ,A a b p s (r+p*s)=k) ∧
    (∃ k:ℤ,A a b p (s-p*r) r=k) := by
  let D:=den p r s
  have d1 : den p s (r+p*s) = -D := by unfold D den;ring
  have d2 : den p (s-p*r) r = -D := by unfold D den;ring
  have h1 : D∣b*(r+p*s)+a*s := by
    obtain ⟨k,hk⟩:=h
    obtain ⟨u,v,huv⟩:=hco
    have H : D∣s*(b*(r+p*s)+a*s) := by
      refine ⟨(r+p*s)*k+a,?_⟩
      dsimp [D,den] at hk ⊢
      linear_combination (r+p*s)*hk
    obtain ⟨l,hl⟩:=H
    refine ⟨u*l+v*(b*(r+p*s)+a*s),?_⟩
    change u*s+v*D=1 at huv
    linear_combination (b*(r+p*s)+a*s)*(-huv)+u*hl
  have h2 : D∣b*r+a*(s-p*r) := by
    obtain ⟨k,hk⟩:=h
    obtain ⟨u,v,huv⟩:=hco
    have H : D∣s*(b*r+a*(s-p*r)) := by
      refine ⟨r*k+a,?_⟩
      dsimp [D,den] at hk ⊢
      linear_combination r*hk
    obtain ⟨l,hl⟩:=H
    refine ⟨u*l+v*(b*r+a*(s-p*r)),?_⟩
    change u*s+v*D=1 at huv
    linear_combination (b*r+a*(s-p*r))*(-huv)+u*hl
  constructor
  · apply eval_integer
    · rw [d1]
      exact neg_dvd.mpr h1
    · rw [d1];exact neg_ne_zero.mpr hne
  · apply eval_integer
    · rw [d2]
      exact neg_dvd.mpr h2
    · rw [d2];exact neg_ne_zero.mpr hne
#print axioms solution
end Batch24.GeneratingFunctionIntegerOrbit

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! CEMC Galois 2014 Q4(c). Distances p,q,s between pairs of tangencies
for circles with radii a<b<c. The three arrangements make sums of two
of these distances, in some order, equal to 18,20,22. -/
namespace LeanMathProofs.Range0901_0950.N0946
theorem answer (a b c p q s : ℝ) (ha:0<a) (hab:a<b) (hbc:b<c)
    (hp:0<p) (hq:0<q) (hs:0<s)
    (h1:p^2+(b-a)^2=(b+a)^2)
    (h2:q^2+(c-a)^2=(c+a)^2)
    (h3:s^2+(c-b)^2=(c+b)^2)
    (h4:p+q=18 ∨ p+q=20 ∨ p+q=22)
    (h5:p+s=18 ∨ p+s=20 ∨ p+s=22)
    (h6:q+s=18 ∨ q+s=20 ∨ q+s=22) :
    a=10/3 ∧ b=24/5 ∧ c=15/2 := by
  have hpq : p<q := by
    by_contra! h
    have : 0<a*(c-b) := mul_pos ha (by linarith)
    have : 0≤(p-q)*(p+q) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hqs : q<s := by
    by_contra! h
    have : 0<c*(b-a) := mul_pos (by linarith) (by linarith)
    have : 0≤(q-s)*(q+s) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hv : p=8 ∧ q=10 ∧ s=12 := by
    have hA : p+q=18 := by
      rcases h4 with h|h|h <;> rcases h5 with j|j|j <;> rcases h6 with k|k|k <;> linarith
    have hB : p+s=20 := by
      rcases h5 with j|j|j <;> rcases h6 with k|k|k <;> linarith
    have hC : q+s=22 := by rcases h6 with k|k|k <;> linarith
    exact ⟨by linarith,by linarith,by linarith⟩
  obtain ⟨rfl,rfl,rfl⟩ := hv
  have hab' : a*b=16 := by nlinarith
  have hac' : a*c=25 := by nlinarith
  have hbc' : b*c=36 := by nlinarith
  have ht : 36*a^2=400 := by
    calc
      36*a^2 = (b*c)*a^2 := by rw [hbc']
      _ = (a*b)*(a*c) := by ring
      _ = 400 := by rw [hab',hac']; norm_num
  have haa : a=10/3 := by
    have hf : (a-10/3)*(a+10/3)=0 := by nlinarith
    rcases mul_eq_zero.mp hf with h|h <;> linarith
  rw [haa] at hab' hac'
  exact ⟨haa,by linarith,by linarith⟩
theorem feasible :
    ∃ a b c p q s : ℝ, 0<a ∧ a<b ∧ b<c ∧ 0<p ∧ 0<q ∧ 0<s ∧
      p^2+(b-a)^2=(b+a)^2 ∧ q^2+(c-a)^2=(c+a)^2 ∧
      s^2+(c-b)^2=(c+b)^2 ∧ p+q=18 ∧ p+s=20 ∧ q+s=22 := by
  refine ⟨10/3,24/5,15/2,8,10,12,?_⟩
  norm_num
#print axioms answer
#print axioms feasible
end LeanMathProofs.Range0901_0950.N0946

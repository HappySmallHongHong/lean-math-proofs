import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-!
# Euclid 2025 Q8(a)
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2025/2025EuclidContest.html
Independent pass probabilities p,q,r for the three named people satisfy
p(1-q)=3/20, q(1-r)=1/4, pr=2/5. All probabilities lie in [0,1].
The complement of all three passing has probability 1-pqr.
-/
namespace LeanMathProofs.Range0201_0250.N0246
def Config (p q r : ℝ) : Prop :=
  0≤p ∧ p≤1 ∧ 0≤q ∧ q≤1 ∧ 0≤r ∧ r≤1 ∧
  p*(1-q)=3/20 ∧ q*(1-r)=1/4 ∧ p*r=2/5
theorem failure_probability (p q r : ℝ) (h : Config p q r) :
    p=3/5 ∧ q=3/4 ∧ r=2/3 ∧ 1-p*q*r=7/10 := by
  rcases h with ⟨hp,hp',hq,hq',hr,hr',h1,h2,h3⟩
  have hpq : p*q=p-3/20 := by linarith [h1]
  have hprod : p^2*(q*(1-r))=(p*q)*(p-p*r) := by ring
  rw [h2,hpq,h3] at hprod
  have hfactor : (p-3/5)*(p-2/15)=0 := by nlinarith only [hprod]
  have hbound : 2/5≤p := by nlinarith [mul_nonneg hp (sub_nonneg.mpr hr')]
  have hpp : p=3/5 := by rcases mul_eq_zero.mp hfactor with h | h <;> linarith
  rw [hpp] at hpq h3
  have hqq : q=3/4 := by linarith
  have hrr : r=2/3 := by linarith
  exact ⟨hpp,hqq,hrr,by rw [hpp,hqq,hrr]; norm_num⟩
theorem attainable : Config (3/5) (3/4) (2/3) := by norm_num [Config]
#print axioms failure_probability
#print axioms attainable
end LeanMathProofs.Range0201_0250.N0246

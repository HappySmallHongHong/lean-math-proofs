import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-! Crux 51(10), p453, MA321, proposed Daniel Rasmussen. -/
namespace LeanMathProofs.Range0151_0200.N0155

private theorem gap (t : ℤ) : 0≤t^2-t := by
  by_cases h : 1≤t
  · nlinarith [mul_nonneg (show 0≤t by omega) (show 0≤t-1 by omega)]
  · nlinarith [mul_nonneg (show 0≤-t by omega) (show 0≤1-t by omega)]

private theorem gap_two (t : ℤ) (h0 : t≠0) (h1 : t≠1) : 2≤t^2-t := by
  by_cases h : 2≤t
  · nlinarith [mul_nonneg (show 0≤t-2 by omega) (show 0≤t+1 by omega)]
  · nlinarith [mul_nonneg (show 0≤-t-1 by omega) (show 0≤2-t by omega)]

theorem solution (a b : ℤ) (ha : a≠0) (hb : b≠0) (hc : IsCoprime a b) :
    a^2+b^2 ∣ a^2*b+a*b^2+a*b ↔ a+b+1=0 := by
  constructor
  · intro hd
    have hca : IsCoprime (a^2+b^2) a := by
      obtain ⟨u,v,hv⟩ := hc.symm.pow_left (m:=2)
      refine ⟨u,v-u*a,?_⟩
      linear_combination hv
    have hcb : IsCoprime (a^2+b^2) b := by
      obtain ⟨u,v,hv⟩ := hc.pow_left (m:=2)
      refine ⟨u,v-u*b,?_⟩
      linear_combination hv
    have hcd := hca.mul_right hcb
    have hd' : a^2+b^2 ∣ (a*b)*(a+b+1) := by
      convert hd using 1; ring
    have hs := hcd.dvd_of_dvd_mul_left hd'
    by_cases h1 : a=1 ∧ b=1
    · obtain ⟨rfl,rfl⟩ := h1
      norm_num at hs
    have hdpos : 0<a^2+b^2 := by
      have hsq : 0<a^2 := sq_pos_of_ne_zero ha
      nlinarith [sq_nonneg b]
    have hupper : a+b+1<a^2+b^2 := by
      by_cases h : a=1
      · have hb' : b≠1 := by omega
        nlinarith [gap a,gap_two b hb hb']
      · nlinarith [gap_two a ha h,gap b]
    have hlower : -(a^2+b^2)<a+b+1 := by
      nlinarith [gap (-a),gap (-b)]
    obtain ⟨k,hk⟩ := hs
    by_cases h : k=0
    · simpa [h] using hk
    by_cases hp : 0<k
    · have hm := mul_le_mul_of_nonneg_left (show 1≤k by omega) hdpos.le
      nlinarith
    · have hm := mul_le_mul_of_nonneg_left (show k≤ -1 by omega) hdpos.le
      nlinarith
  · intro h
    refine ⟨0,?_⟩
    calc
      _ = (a*b)*(a+b+1) := by ring
      _ = _ := by rw [h,mul_zero,mul_zero]
end LeanMathProofs.Range0151_0200.N0155
#print axioms LeanMathProofs.Range0151_0200.N0155.solution

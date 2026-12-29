import Mathlib.Tactic

namespace LeanMathProofs.Range1301_1350.N1339
-- She, Integers 25 (2025), A103, Lemma 5, p.3.
private theorem orderedCube (u v : ℤ) (h : 0 < u^3-v^3) : u > v := by
  by_contra hh
  have hh' : u ≤ v := le_of_not_gt hh
  have hq : 0 ≤ u^2+u*v+v^2 := by nlinarith [sq_nonneg (u+v), sq_nonneg u, sq_nonneg v]
  have hm := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh') hq
  nlinarith
theorem solution (u v : ℤ) :
    (u^3-v^3=2 ↔ u=1 ∧ v= -1) ∧
    (u^3-v^3=1 ↔ (u=1 ∧ v=0) ∨ (u=0 ∧ v= -1)) := by
  have aux (k : ℤ) (hk : k=1 ∨ k=2) (he : u^3-v^3=k) :
      1 ≤ u-v ∧ u-v ≤ 2 ∧ -1 ≤ v ∧ v ≤ 1 := by
    have hu := orderedCube u v (by omega : 0 < u^3-v^3)
    have hq : 1 ≤ u^2+u*v+v^2 := by
      have hs : 1 ≤ (u-v)^2 := by nlinarith [sq_nonneg (u-v-1)]
      nlinarith [sq_nonneg (u+v)]
    have hm := mul_le_mul_of_nonneg_left hq (by omega : 0 ≤ u-v)
    have e : (u-v)*(u^2+u*v+v^2)=k := by linarith [he, show (u-v)*(u^2+u*v+v^2)=u^3-v^3 by ring]
    have hq2 : u^2+u*v+v^2 ≤ 2 := by
      have hm2 := mul_le_mul_of_nonneg_right (show 1 ≤ u-v by omega) (by omega : 0 ≤ u^2+u*v+v^2)
      omega
    have hv2 : v^2 ≤ 2 := by
      nlinarith [sq_nonneg (2*u+v)]
    have vl : -1 ≤ v := by
      by_contra! hh
      have H : v ≤ -2 := by omega
      nlinarith [mul_nonneg (show 0 ≤ -v-2 by omega) (show 0 ≤ -v+2 by omega)]
    have vh : v ≤ 1 := by
      by_contra! hh
      have H : 2 ≤ v := by omega
      nlinarith [mul_nonneg (show 0 ≤ v-2 by omega) (show 0 ≤ v+2 by omega)]
    exact ⟨by omega,by omega,vl,vh⟩
  constructor <;> constructor
  · intro he
    obtain ⟨h1,h2,h3,h4⟩ := aux 2 (Or.inr rfl) he
    have h5 : 0 ≤ u := by omega
    have h6 : u ≤ 3 := by omega
    interval_cases v <;> interval_cases u <;> norm_num at *
  · rintro ⟨rfl,rfl⟩; norm_num
  · intro he
    obtain ⟨h1,h2,h3,h4⟩ := aux 1 (Or.inl rfl) he
    have h5 : 0 ≤ u := by omega
    have h6 : u ≤ 3 := by omega
    interval_cases v <;> interval_cases u <;> norm_num at *
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> norm_num
#print axioms solution
end LeanMathProofs.Range1301_1350.N1339

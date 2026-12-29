import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
namespace LeanMathProofs.Range0101_0150.N0134
theorem swiss2022_n1 (m p : ℕ) (hm : 0 < m) (hp : p.Prime) :
    p^2 + p*m = m^3 ↔ m = 2 ∧ p = 2 := by
  constructor
  · intro h
    have hd : p ∣ m^3 := ⟨p+m,by nlinarith⟩
    have hdm : p ∣ m := hp.dvd_of_dvd_pow hd
    obtain ⟨k,hk⟩ := hdm
    have hkpos : 0 < k := by
      by_contra! hh
      have hk0 : k = 0 := by omega
      simp [hk0] at hk
      omega
    have hpp : 0 < p := hp.pos
    have hp2 : 2 ≤ p := hp.two_le
    have he : p^2*(1+k)=p^2*(p*k^3) := by rw [hk] at h; nlinarith
    have he' : 1+k=p*k^3 := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < p^2) he
    have hk1 : k = 1 := by
      by_contra! hn
      have h2 : 2 ≤ k := by omega
      have hnon : 0 ≤ (k-2)*(k+1) := Nat.zero_le _
      have hsq : k+1 ≤ k^2 := by nlinarith [Nat.mul_le_mul_left k h2]
      have hc : k^2 ≤ k^3 := by nlinarith [Nat.mul_le_mul_left (k^2) hkpos]
      have hp3 := Nat.mul_le_mul_right (k^3) hp2
      omega
    subst k
    simp at hk he'
    omega
  · rintro ⟨rfl,rfl⟩
    decide
#print axioms swiss2022_n1
end LeanMathProofs.Range0101_0150.N0134

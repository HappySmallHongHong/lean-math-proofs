import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace LeanMathProofs.Range0101_0150.N0135
theorem swiss2022_n2 (n d : ℕ) (hn : 0<n) (hd : 0<d) (hdiv : d ∣ n)
    (h : n+1 ∣ d^2+d+1) : d^2+d+1=n+1 := by
  obtain ⟨k,hk⟩ := hdiv
  obtain ⟨t,ht⟩ := h
  have hkpos : 0 < k := by
    by_contra! hh
    have hk0 : k=0 := by omega
    simp [hk0] at hk
    omega
  have htpos : 0<t := by
    by_contra! hh
    have ht0 : t=0 := by omega
    simp [ht0] at ht
  have hdle : d≤n := Nat.le_of_dvd hn ⟨k,hk⟩
  have htbound : t≤d := by
    by_contra! hc
    have hh := Nat.mul_le_mul hdle (by omega : d+1≤t)
    have hh2 := Nat.mul_le_mul (by omega : d+1≤n+1) (by omega : d+1≤t)
    nlinarith
  have hmod : d ∣ (t-1) := by
    have hdvd : d ∣ d*t*k := ⟨t*k,by ring⟩
    have hsum : d*t*k+t = d*(d+1)+1 := by rw [hk] at ht; nlinarith
    have hsum' : d*(t*k)+(t-1)=d*(d+1) := by
      have hsub : t-1+1=t := by omega
      nlinarith
    have hdvd' : d ∣ d*(t*k)+(t-1) := by rw [hsum']; exact ⟨d+1,rfl⟩
    exact (Nat.dvd_add_iff_right (show d ∣ d*(t*k) from ⟨t*k,rfl⟩)).mpr hdvd'
  have ht1 : t=1 := by
    by_contra! hh
    have hz : 0 < t-1 := by omega
    have hh' := Nat.le_of_dvd hz hmod
    omega
  simpa [ht1] using ht
#print axioms swiss2022_n2
end LeanMathProofs.Range0101_0150.N0135

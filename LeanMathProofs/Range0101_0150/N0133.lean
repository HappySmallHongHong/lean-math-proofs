import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace LeanMathProofs.Range0101_0150.N0133
theorem swiss2021_n2 (n : ℕ) (hn : 2≤n) :
    (∀ d : ℕ, 1<d → d∣n → d^2+n ∣ n^2+d) ↔ n.Prime := by
  constructor
  · intro h
    by_contra hp
    obtain ⟨d,hd,hde,hdn⟩ := (Nat.not_prime_iff_exists_dvd_lt hn).mp hp
    obtain ⟨k,hk⟩ := hd
    have hk2 : 1<k := by
      by_contra! hh
      have hc := Nat.mul_le_mul_left d hh
      omega
    have hkdiv : k∣n := ⟨d,by nlinarith⟩
    obtain ⟨a,ha⟩ := h d (by omega) ⟨k,hk⟩
    obtain ⟨b,hb⟩ := h k hk2 hkdiv
    have hdpos : 0<d := by omega
    have hkpos : 0<k := by omega
    have he1 : d*(d*k^2+1)=d*((d+k)*a) := by rw [hk] at ha; nlinarith
    have he2 : k*(k*d^2+1)=k*((d+k)*b) := by rw [hk] at hb; nlinarith
    have h1 := Nat.eq_of_mul_eq_mul_left hdpos he1
    have h2 := Nat.eq_of_mul_eq_mul_left hkpos he2
    have he3 : (d+k)*(a+b)=(d+k)*(d*k)+2 := by nlinarith
    have hdiv : d+k ∣ (d+k)*(d*k)+2 := ⟨a+b,he3.symm⟩
    have h2div : d+k ∣ 2 := (Nat.dvd_add_iff_right (show d+k ∣ (d+k)*(d*k) from ⟨d*k,rfl⟩)).mpr hdiv
    have hle := Nat.le_of_dvd (by decide : 0<2) h2div
    omega
  · intro hp d hd hdvd
    have he : d=n := (Nat.dvd_prime hp).mp hdvd |>.resolve_left (by omega)
    subst d
    exact dvd_refl _
#print axioms swiss2021_n2
end LeanMathProofs.Range0101_0150.N0133

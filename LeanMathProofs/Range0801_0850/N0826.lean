import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic
namespace LeanMathProofs.Range0801_0850.N0826

theorem gap (a b n : ℕ) (h : b=a+2) (hp : a*b=2^n) : a=2 ∧ b=4 := by
  have da : a∣2^n := ⟨b,hp.symm⟩
  have db : b∣2^n := ⟨a,by rw [mul_comm]; exact hp.symm⟩
  obtain ⟨i,hi,hai⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp da
  obtain ⟨j,hj,hbj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp db
  have hij : i≤j := by
    by_contra! hc
    have he := Nat.pow_lt_pow_right (show 1<2 by decide) hc
    omega
  have hab : a∣b := by
    rw [hai,hbj]
    exact pow_dvd_pow _ hij
  have h2 : a∣2 := by
    have hs : a∣b-a := Nat.dvd_sub hab (dvd_refl a)
    simpa [h] using hs
  rcases (Nat.dvd_prime Nat.prime_two).mp h2 with h1|h2
  · have hb3 : b=3 := by omega
    have hj2 : j<2 := by
      by_contra! hh
      have hk := Nat.pow_le_pow_right (show 0<2 by decide) hh
      norm_num at hk
      omega
    interval_cases j <;> norm_num at hbj <;> omega
  · omega

theorem integer_positive_power (x : ℤ) (n : ℕ)
    (h : (x-8)*(x-10)=(2:ℤ)^n) : (x=6 ∨ x=12) ∧ n=3 := by
  have hpos : 0<(2:ℤ)^n := by positivity
  have hs : x<8 ∨ 10<x := by
    by_contra! hc
    have hbad : (x-8)*(x-10)≤0 := mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
    omega
  have habs := congrArg Int.natAbs h
  simp only [Int.natAbs_mul,Int.natAbs_pow] at habs
  norm_num at habs
  have hx : x=6 ∨ x=12 := by
    rcases hs with hs|hs
    · have ha : ((x-8).natAbs:ℤ)=8-x := by rw [← Int.natAbs_neg (x-8),Int.natAbs_of_nonneg (by omega)]; ring
      have hb : ((x-10).natAbs:ℤ)=10-x := by rw [← Int.natAbs_neg (x-10),Int.natAbs_of_nonneg (by omega)]; ring
      have hh : (x-10).natAbs=(x-8).natAbs+2 := by omega
      obtain ⟨ha2,hb4⟩ := gap _ _ n hh habs
      left; omega
    · have ha : ((x-8).natAbs:ℤ)=x-8 := Int.natAbs_of_nonneg (by omega)
      have hb : ((x-10).natAbs:ℤ)=x-10 := Int.natAbs_of_nonneg (by omega)
      have hh : (x-8).natAbs=(x-10).natAbs+2 := by omega
      obtain ⟨hb2,ha4⟩ := gap _ _ n hh (by rw [mul_comm]; exact habs)
      right; omega
  have hn : (2:ℤ)^n=2^3 := by rcases hx with rfl|rfl <;> norm_num at h ⊢ <;> omega
  have hn' : (2:ℕ)^n=2^3 := by exact_mod_cast hn
  have hn3 : n=3 := by
    rcases lt_trichotomy n 3 with hh|hh|hh
    · have hlt := Nat.pow_lt_pow_right (show 1<2 by decide) hh; omega
    · exact hh
    · have hlt := Nat.pow_lt_pow_right (show 1<2 by decide) hh; omega
  exact ⟨hx,hn3⟩

theorem classification (x y : ℤ) :
    ((x:ℚ)-8)*((x:ℚ)-10)=(2:ℚ)^y ↔ (x=6 ∨ x=12) ∧ y=3 := by
  constructor
  · intro h
    have hy : 0≤y := by
      by_contra! hn
      have hlt := zpow_lt_one_of_neg₀ (show (1:ℚ)<2 by norm_num) hn
      have hp : 0<(2:ℚ)^y := by positivity
      have heq : (((x-8)*(x-10):ℤ):ℚ)=(2:ℚ)^y := by push_cast; exact h
      have hh : 0<((x-8)*(x-10):ℤ) ∧ (x-8)*(x-10)<1 := by
        constructor
        · exact_mod_cast (show 0<(((x-8)*(x-10):ℤ):ℚ) by rw [heq]; exact hp)
        · exact_mod_cast (show (((x-8)*(x-10):ℤ):ℚ)<1 by rw [heq]; exact hlt)
      omega
    have heq : ((x:ℚ)-8)*((x:ℚ)-10)=(2:ℚ)^y.toNat := by
      rw [← zpow_natCast,Int.toNat_of_nonneg hy]
      exact h
    have hz : (x-8)*(x-10)=(2:ℤ)^y.toNat := by exact_mod_cast heq
    obtain ⟨hx,hy3⟩ := integer_positive_power x y.toNat hz
    exact ⟨hx,by omega⟩
  · rintro ⟨(rfl|rfl),rfl⟩ <;> norm_num
#print axioms gap
#print axioms integer_positive_power
#print axioms classification
end LeanMathProofs.Range0801_0850.N0826

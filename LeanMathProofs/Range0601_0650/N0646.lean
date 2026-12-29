import Mathlib.Data.Nat.Digits
import Mathlib.Tactic

namespace LeanMathProofs.Range0601_0650.N0646

theorem pow_above (n : ℕ) (hn : 3≤n) : 10^(n+1)<26^n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1 : 10^k≤26^k := Nat.pow_le_pow_left (by decide) _
  have hp : 0<26^k := by positivity
  calc
    10^(3+k+1) = 10^4*10^k := by rw [←pow_add]; congr 1; omega
    _ ≤ 10^4*26^k := Nat.mul_le_mul_left _ h1
    _ < 26^3*26^k := (Nat.mul_lt_mul_right hp).2 (by decide)
    _ = 26^(3+k) := by rw [pow_add]

theorem no_threshold (n m : ℕ) (hn : 3≤n) :
    ¬ (26^n<10^m ∧ 10^m≤26^n+2^n) := by
  rintro ⟨hlo,hhi⟩
  have hm : n+2≤m := by
    by_contra! hbad
    have hle : 10^m≤10^(n+1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hgt := pow_above n hn
    omega
  have hd : 2^(n+2)∣10^m := dvd_trans (pow_dvd_pow 2 hm) (pow_dvd_pow_of_dvd (by decide : (2:ℕ)∣10) m)
  obtain ⟨k,hk⟩ := hd
  have hk' : 10^m=2^n*(4*k) := by rw [hk,pow_add]; ring
  have he : 26^n=2^n*13^n := by rw [←mul_pow]; rfl
  rw [hk',he] at hlo hhi
  have hp : 0<2^n := by positivity
  have h0 : 13^n<4*k := (Nat.mul_lt_mul_left hp).mp hlo
  have h1 : 4*k≤13^n+1 := by
    apply (Nat.mul_le_mul_left_iff hp).mp
    simpa [Nat.mul_add] using hhi
  have heq : 4*k=13^n+1 := by omega
  have hmod : 13^n%4=1 := by rw [Nat.pow_mod]; simp
  omega

theorem same_length (n : ℕ) :
    (Nat.digits 10 (26^n)).length=(Nat.digits 10 (26^n+2^n)).length := by
  classical
  have hp1 : 26^n≠0 := by positivity
  have hp2 : 26^n+2^n≠0 := by positivity
  rw [Nat.digits_len _ _ (by decide) hp1,Nat.digits_len _ _ (by decide) hp2]
  congr 1
  by_cases hn : n<3
  · interval_cases n
    · have h1 : Nat.log 10 (26^0)=0 := Nat.log_eq_of_pow_le_of_lt_pow (by decide) (by decide)
      have h2 : Nat.log 10 (26^0+2^0)=0 := Nat.log_eq_of_pow_le_of_lt_pow (by decide) (by decide)
      exact h1.trans h2.symm
    · have h1 : Nat.log 10 (26^1)=1 := Nat.log_eq_of_pow_le_of_lt_pow (by decide) (by decide)
      have h2 : Nat.log 10 (26^1+2^1)=1 := Nat.log_eq_of_pow_le_of_lt_pow (by decide) (by decide)
      exact h1.trans h2.symm
    · have h1 : Nat.log 10 (26^2)=2 := Nat.log_eq_of_pow_le_of_lt_pow (by decide) (by decide)
      have h2 : Nat.log 10 (26^2+2^2)=2 := Nat.log_eq_of_pow_le_of_lt_pow (by decide) (by decide)
      exact h1.trans h2.symm
  · have hmono : Nat.log 10 (26^n)≤Nat.log 10 (26^n+2^n) :=
      Nat.log_mono_right (Nat.le_add_right _ _)
    apply Nat.le_antisymm hmono
    by_contra! hne
    have hlog : Nat.log 10 (26^n)+1≤Nat.log 10 (26^n+2^n) := by omega
    have hlt : 26^n<10^(Nat.log 10 (26^n)+1) := Nat.lt_pow_succ_log_self (by decide) _
    have hpow : 10^(Nat.log 10 (26^n)+1)≤10^(Nat.log 10 (26^n+2^n)) :=
      Nat.pow_le_pow_right (by decide) hlog
    have hhi := Nat.pow_log_le_self 10 hp2
    exact no_threshold n _ (by omega) ⟨hlt.trans_le hpow,hhi⟩

#print axioms pow_above
#print axioms no_threshold
#print axioms same_length
end LeanMathProofs.Range0601_0650.N0646

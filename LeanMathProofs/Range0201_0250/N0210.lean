import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
namespace LeanMathProofs.Range0201_0250.N0210
private theorem pow_bound (e : ℕ) (he : 3≤e) : e+3<2^e := by
  induction e with
  | zero => omega
  | succ e ih =>
    by_cases hh : 3≤e
    · have h := ih hh
      rw [pow_succ]
      omega
    · have he' : e=2 := by omega
      subst e; decide
theorem bmo2023_r1_q4 (n : ℕ) (hn : 0<n) :
    (∃ s : ℕ, n*2^n+1=s^2) ↔ n=2∨n=3 := by
  constructor
  · rintro ⟨s,hs⟩
    have hnle : n≤4 := by
      by_contra! hn5
      let e := n-2
      have he : 3≤e := by dsimp [e]; omega
      have hne : n=e+2 := by dsimp [e]; omega
      have hpow : 2^n=4*2^e := by rw [hne,pow_add]; ring
      have hs' : 4*(n*2^e)+1=s^2 := by rw [hpow] at hs; nlinarith
      have hsmod : s%2=1 := by
        have hh := congrArg (fun u : ℕ => u%2) hs'
        dsimp only at hh
        rw [Nat.add_mod,Nat.mul_mod,Nat.pow_mod] at hh
        have hlt := Nat.mod_lt s (by decide : 0<2)
        interval_cases s%2 <;> norm_num at hh ⊢
      let t := s/2
      have hst : s=2*t+1 := by dsimp [t]; omega
      have htpos : 0<t := by
        by_contra! hh
        have hz : t=0 := Nat.le_antisymm hh (Nat.zero_le _)
        rw [hst,hz] at hs'
        have hnprod : 0<n*2^e := by positivity
        nlinarith
      have hprod : t*(t+1)=n*2^e := by rw [hst] at hs'; nlinarith
      have hd : 2^e∣t*(t+1) := ⟨n,by nlinarith⟩
      have hdlim : 2^e≤t+1 := by
        by_cases hodd : ¬ (2:ℕ)∣t
        · have hc := (Nat.prime_two.coprime_iff_not_dvd).2 hodd
          have hdd := (hc.pow_left e).dvd_of_dvd_mul_left hd
          exact Nat.le_of_dvd (by omega) hdd
        · have hd2 : ¬ (2:ℕ)∣t+1 := by
            rw [Nat.dvd_iff_mod_eq_zero] at hodd ⊢
            push_neg at hodd
            omega
          have hc := (Nat.prime_two.coprime_iff_not_dvd).2 hd2
          have hdd := (hc.pow_left e).dvd_of_dvd_mul_right hd
          exact (Nat.le_of_dvd htpos hdd).trans (by omega)
      have hval := pow_bound e he
      have hgt : n<t := by omega
      have hmu := Nat.mul_lt_mul_of_pos_right hgt (show 0<2^e by positivity)
      have hmul := Nat.mul_le_mul_left t hdlim
      nlinarith
    interval_cases n
    · simp at hs
      have hb : s≤2 := by nlinarith
      interval_cases s <;> norm_num at hs
    · exact Or.inl rfl
    · exact Or.inr rfl
    · norm_num at hs
      have hb : s≤9 := by nlinarith
      interval_cases s <;> norm_num at hs
  · rintro (rfl|rfl)
    · exact ⟨3,by decide⟩
    · exact ⟨5,by decide⟩
#print axioms bmo2023_r1_q4
end LeanMathProofs.Range0201_0250.N0210

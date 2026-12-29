import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

namespace LeanMathProofs.Range0001_0050.N0006

/-- A ramp consists of positive strictly increasing terms in a divisibility chain.
    For distinct positive terms, divisibility forces precisely this ordering. -/
def RampSum (m : ℕ) : Prop :=
  ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ a ∣ b ∧ b ∣ c ∧ a+b+c=m

/-- The original condition states distinctness rather than orderedness. -/
theorem rampSum_iff_original (m : ℕ) :
    RampSum m ↔ (∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ∣ b ∧ b ∣ c ∧ a+b+c=m) := by
  constructor
  · rintro ⟨a,b,c,ha,hab,hbc,hda,hdb,h⟩
    exact ⟨a,b,c,ha,by omega,by omega,by omega,by omega,by omega,hda,hdb,h⟩
  · rintro ⟨a,b,c,ha,hb,hc,hab,hac,hbc,hda,hdb,h⟩
    have hab' := Nat.le_of_dvd hb hda
    have hbc' := Nat.le_of_dvd hc hdb
    exact ⟨a,b,c,ha,by omega,by omega,hda,hdb,h⟩

private theorem proper_dvd_twice {a b : ℕ} (_ha : 0 < a) (hab : a < b) (hdiv : a ∣ b) :
    2*a ≤ b := by
  obtain ⟨k,hk⟩ := hdiv
  have hk2 : 2 ≤ k := by
    by_contra! hn
    interval_cases k <;> simp_all
  calc
    2*a = a*2 := by ring
    _ ≤ a*k := Nat.mul_le_mul_left _ hk2
    _ = b := hk.symm

private theorem ramp_ge7 {m : ℕ} (h : RampSum m) : 7 ≤ m := by
  obtain ⟨a,b,c,ha,hab,hbc,hdab,hdbc,hs⟩ := h
  have hb : 0 < b := by omega
  have h1 := proper_dvd_twice ha hab hdab
  have h2 := proper_dvd_twice hb hbc hdbc
  omega

private theorem not_ramp8 : ¬ RampSum 8 := by
  rintro ⟨a,b,c,ha,hab,hbc,hdab,hdbc,hs⟩
  have hb : 0 < b := by omega
  have h1 := proper_dvd_twice ha hab hdab
  have h2 := proper_dvd_twice hb hbc hdbc
  have ha1 : a=1 := by omega
  have hb2 : b=2 := by omega
  have hc5 : c=5 := by omega
  rw [hb2,hc5] at hdbc
  norm_num at hdbc

private theorem odd_ramp {m : ℕ} (hm : 7 ≤ m) (ho : Odd m) : RampSum m := by
  obtain ⟨k,hk⟩ := ho
  have hk3 : 3 ≤ k := by omega
  have hdiv : 2 ∣ m-3 := by
    refine ⟨k-1,?_⟩
    omega
  exact ⟨1,2,m-3,by omega,by omega,by omega,one_dvd _,hdiv,by omega⟩

private theorem pow2_ramp {n : ℕ} (hn : 4 ≤ n) : RampSum (2^n) := by
  obtain ⟨j,hj⟩ : ∃ j : ℕ, n=4+j := ⟨n-4,by omega⟩
  subst n
  let t : ℕ := 2^j
  have ht : 0 < t := by dsimp [t]; positivity
  refine ⟨t,3*t,12*t,ht,by omega,by omega,⟨3,by ring⟩,⟨4,by ring⟩,?_⟩
  rw [pow_add]
  change t+3*t+12*t=2^4*t
  ring

/-- British Mathematical Olympiad Round 1, November 2025, Q1:
    all positive prime powers except 2, 3, 4, 5, 8 are sums of ramps.
    Source: https://bmos.ukmt.org.uk/home/bmo1-2026.pdf -/
theorem bmo1_2025_q1 (p n : ℕ) (hp : p.Prime) (hn : 0 < n) :
    RampSum (p^n) ↔ (p^n ≠ 2 ∧ p^n ≠ 3 ∧ p^n ≠ 4 ∧ p^n ≠ 5 ∧ p^n ≠ 8) := by
  constructor
  · intro h
    have hm := ramp_ge7 h
    have h8 : p^n ≠ 8 := by
      intro e
      exact not_ramp8 (e ▸ h)
    exact ⟨by omega,by omega,by omega,by omega,h8⟩
  · rintro ⟨h2,h3,h4,h5,h8⟩
    by_cases hp2 : p=2
    · subst p
      have hn4 : 4 ≤ n := by
        by_contra! h
        interval_cases n <;> norm_num at *
      exact pow2_ramp hn4
    · have hodd : Odd p := hp.odd_of_ne_two hp2
      have hoddn : Odd (p^n) := hodd.pow
      have hp2le : 2 ≤ p := hp.two_le
      have hpow : p ≤ p^n := by
        obtain ⟨j,hj⟩ : ∃ j : ℕ, n=j+1 := ⟨n-1,by omega⟩
        subst n
        rw [pow_succ, mul_comm]
        have hpos : 0 < p^j := by positivity
        calc
          p = p*1 := by ring
          _ ≤ p*p^j := Nat.mul_le_mul_left _ hpos
      have hm : 7 ≤ p^n := by
        obtain ⟨k,hk⟩ := hoddn
        omega
      exact odd_ramp hm hoddn

#print axioms bmo1_2025_q1
end LeanMathProofs.Range0001_0050.N0006

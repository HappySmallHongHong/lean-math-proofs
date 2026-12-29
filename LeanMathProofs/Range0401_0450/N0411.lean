import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

namespace LeanMathProofs.Range0401_0450.N0411

/-- Three prime factors counted with multiplicity; 2 is one of them. -/
theorem consecutive_odd_prime_sum (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (h : p<q) (ho : p%2=1) (ho' : q%2=1)
    (hnext : ∀ r, p<r → r<q → ¬ Nat.Prime r) :
    ∃ a b : ℕ, Nat.Prime a ∧ Nat.Prime b ∧ 2*a*b ∣ p+q := by
  let m := (p+q)/2
  have hq2 := hq.two_le
  have hm1 : p<m := by dsimp [m]; omega
  have hm2 : m<q := by dsimp [m]; omega
  have hm3 : 2*m=p+q := by dsimp [m]; omega
  have hm : 2≤m := by have := hp.two_le; omega
  have hnp := hnext m hm1 hm2
  obtain ⟨a,ha,had⟩ := Nat.exists_prime_and_dvd (n:=m) (by omega : m≠1)
  obtain ⟨k,hk⟩ := had
  have hkle : 2≤k := by
    by_contra! hbad
    interval_cases k
    · simp at hk; omega
    · simp at hk; rw [hk] at hnp; exact hnp ha
  obtain ⟨b,hb,hbd⟩ := Nat.exists_prime_and_dvd (n:=k) (by omega : k≠1)
  obtain ⟨l,hl⟩ := hbd
  refine ⟨a,b,ha,hb,l,?_⟩
  rw [←hm3,hk,hl]
  ring

#print axioms consecutive_odd_prime_sum
end LeanMathProofs.Range0401_0450.N0411

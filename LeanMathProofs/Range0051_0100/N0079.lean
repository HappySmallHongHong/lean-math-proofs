import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

namespace LeanMathProofs.Range0051_0100.N0079

private theorem adjacent_primes (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hle : p ≤ q) (hd : q ∣ p^2-1) : p=2 ∧ q=3 := by
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hpos : 0 < p-1 := by omega
  have hpp : p-1+1=p := by omega
  have hprod : (p-1)*(p+1)=p^2-1 := by
    have hh : (p-1+1)*(p+1)=p*(p+1) := congrArg (fun t : ℕ => t*(p+1)) hpp
    have hh' : (p-1)*(p+1)+1=p^2 := by nlinarith
    omega
  have hd' : q ∣ (p-1)*(p+1) := by rwa [hprod]
  have hp1 : q ∣ p+1 := by
    rcases hq.dvd_mul.mp hd' with h | h
    · have hqle := Nat.le_of_dvd hpos h
      omega
    · exact h
  have hqle := Nat.le_of_dvd (by omega : 0 < p+1) hp1
  have hneq : p ≠ q := by
    intro he
    subst q
    have hu : p ∣ 1 := (Nat.dvd_add_iff_right (dvd_refl p)).mpr hp1
    have hv := Nat.le_of_dvd (by decide : 0 < 1) hu
    omega
  have hsucc : q=p+1 := by omega
  by_cases he : p=2
  · exact ⟨he,by omega⟩
  · have hqne : q ≠ 2 := by omega
    obtain ⟨u,hu⟩ := hp.odd_of_ne_two he
    obtain ⟨v,hv⟩ := hq.odd_of_ne_two hqne
    omega

private theorem ordered_solution (n p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hle : p ≤ q) (hdq : q ∣ n) (he : n+1=p^2+q^2) : n=12 := by
  have hpow : q ∣ q^2 := ⟨q,by ring⟩
  have hpsq : 1 ≤ p^2 := by have h := hp.two_le; nlinarith
  have he' : n = (p^2-1)+q^2 := by omega
  have hsum : q ∣ q^2+(p^2-1) := by convert hdq using 1; omega
  have hd : q ∣ p^2-1 := (Nat.dvd_add_iff_right hpow).mpr hsum
  obtain ⟨rfl,rfl⟩ := adjacent_primes p q hp hq hle hd
  omega

/-- Swiss MO 2027 Senior N1 (Junior N2), all integers n > 1 admitting prime divisors p,q
with n=p²+q²−1.
Source: https://imosuisse.github.io/files/exams/second-round-2027-english.pdf -/
theorem swissMO2027_n1 (n : ℕ) (_hn : 1<n) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ∣ n ∧ q ∣ n ∧ n=p^2+q^2-1) ↔ n=12 := by
  constructor
  · rintro ⟨p,q,hp,hq,hdp,hdq,he⟩
    have hpos : 1 ≤ p^2+q^2 := by have h := hp.two_le; nlinarith
    have he' : n+1=p^2+q^2 := by omega
    rcases le_total p q with hpq | hqp
    · exact ordered_solution n p q hp hq hpq hdq he'
    · exact ordered_solution n q p hq hp hqp hdp (by omega)
  · rintro rfl
    exact ⟨2,3,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩

#print axioms swissMO2027_n1
end LeanMathProofs.Range0051_0100.N0079

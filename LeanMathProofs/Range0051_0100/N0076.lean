import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

namespace LeanMathProofs.Range0051_0100.N0076

private theorem square_parity (n : ℕ) : n^2 % 2 = n % 2 := by
  rw [Nat.pow_mod]
  have h : n%2 < 2 := Nat.mod_lt _ (by decide)
  interval_cases (n%2) <;> decide

private theorem prime_factor_pair (p k : ℕ) (hp : p.Prime) (hk : 1<k)
    (he : k^2=5*p+1) : k=4 ∨ k=6 := by
  have hpp : k-1+1=k := by omega
  have hprod : (k-1)*(k+1)=5*p := by
    have hh := congrArg (fun t : ℕ => t*(k+1)) hpp
    nlinarith
  have hd : p ∣ (k-1)*(k+1) := ⟨5,by nlinarith⟩
  have hppos := hp.pos
  have hp2 := hp.two_le
  rcases hp.dvd_mul.mp hd with h | h
  · obtain ⟨u,hu⟩ := h
    have h1 : p*(u*(k+1))=p*5 := by
      calc
        p*(u*(k+1)) = (k-1)*(k+1) := by rw [hu]; ring
        _ = p*5 := by nlinarith
    have h2 : u*(k+1)=5 := Nat.eq_of_mul_eq_mul_left hppos h1
    have hu0 : 0<u := by
      by_contra! h0
      have hu' : u=0 := by omega
      simp [hu'] at hu
      omega
    have hkl : k+1≤5 := Nat.le_of_dvd (by decide) ⟨u, by nlinarith⟩
    have hk4 : k≤4 := by omega
    interval_cases k <;> norm_num at he ⊢ <;> omega
  · obtain ⟨u,hu⟩ := h
    have h1 : p*((k-1)*u)=p*5 := by
      calc
        p*((k-1)*u) = (k-1)*(k+1) := by rw [hu]; ring
        _ = p*5 := by nlinarith
    have h2 : (k-1)*u=5 := Nat.eq_of_mul_eq_mul_left hppos h1
    have hkl : k-1≤5 := Nat.le_of_dvd (by decide) ⟨u,h2.symm⟩
    have hk6 : k≤6 := by omega
    interval_cases k <;> norm_num at he ⊢ <;> omega

/-- Swiss MO Second Round 2026 N1.
Source: https://imosuisse.github.io/files/exams/second-round-2026-english.pdf -/
theorem swissMO2026_n1 (p q n : ℕ) (hp : p.Prime) (hq : q.Prime) (hn : 0<n) :
    20*p+26*q=n^2+48 ↔ (p=3 ∧ q=2 ∧ n=8) ∨ (p=7 ∧ q=2 ∧ n=12) := by
  constructor
  · intro h
    have hneven : n%2=0 := by have hs := square_parity n; omega
    have hnd : 2 ∣ n := Nat.dvd_iff_mod_eq_zero.mpr hneven
    obtain ⟨k,hk⟩ := hnd
    have hkpos : 0<k := by omega
    have h' : 20*p+26*q=4*k^2+48 := by rw [hk] at h; nlinarith
    have hqeven : q%2=0 := by omega
    have hq2 : q=2 := ((Nat.dvd_prime hq).mp (Nat.dvd_iff_mod_eq_zero.mpr hqeven)).resolve_left (by decide) |>.symm
    subst q
    have hsq : k^2=5*p+1 := by nlinarith
    have hk2 : 1<k := by have hpp := hp.two_le; nlinarith
    rcases prime_factor_pair p k hp hk2 hsq with h4 | h6
    · subst k
      exact Or.inl ⟨by omega,rfl,by omega⟩
    · subst k
      exact Or.inr ⟨by omega,rfl,by omega⟩
  · rintro (⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩) <;> norm_num

#print axioms swissMO2026_n1
end LeanMathProofs.Range0051_0100.N0076

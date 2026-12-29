import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace LeanMathProofs.Range0051_0100.N0099
private theorem product_large (p q r : ℕ) (hp : 2≤p) (hq : 2≤q) (hr : 2≤r) :
    p+q+r < p*q*r := by
  have h1 : 4*p≤p*q*r := by
    have hqr := Nat.mul_le_mul hq hr
    simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using Nat.mul_le_mul_left p hqr
  have h2 : 2*(q+r)≤p*q*r := by
    have hqr : q+r≤q*r := by
      have hh := Nat.mul_le_mul_left q hr
      have hh' := Nat.mul_le_mul_right r hq
      omega
    exact (Nat.mul_le_mul (show 2≤p from hp) hqr).trans_eq (by ring)
  omega

private theorem two_factors (q r : ℕ) (hq : q.Prime) (hr : r.Prime)
    (h : q*r=101+q+r) : (q=2 ∧ r=103) ∨ (q=103 ∧ r=2) := by
  have h2 := hq.two_le
  have h3 := hr.two_le
  have hf : (q-1)*(r-1)=102 := by
    have hq' : q-1+1=q := by omega
    have hr' : r-1+1=r := by omega
    nlinarith
  have hle : q≤103 := by
    have hh := Nat.mul_le_mul_left (q-1) (show 1≤r-1 by omega)
    omega
  have hdiv : q-1 ∣ 102 := ⟨r-1,hf.symm⟩
  -- The positive divisors of 102 are checked exactly.
  have hqc : q=2 ∨ q=3 ∨ q=4 ∨ q=7 ∨ q=18 ∨ q=35 ∨ q=52 ∨ q=103 := by
    interval_cases q <;> norm_num at hdiv ⊢
  rcases hqc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · omega
  · have : r=52 := by omega
    subst r
    exact False.elim ((by decide : ¬ Nat.Prime 52) hr)
  · exact False.elim ((by decide : ¬ Nat.Prime 4) hq)
  · have : r=18 := by omega
    subst r
    exact False.elim ((by decide : ¬ Nat.Prime 18) hr)
  · exact False.elim ((by decide : ¬ Nat.Prime 18) hq)
  · exact False.elim ((by decide : ¬ Nat.Prime 35) hq)
  · exact False.elim ((by decide : ¬ Nat.Prime 52) hq)
  · omega

theorem solution (p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    (p*q*r=101*(p+q+r) ∨ p+q+r=101*(p*q*r)) ↔
    (p=101 ∧ ((q=2 ∧ r=103) ∨ (q=103 ∧ r=2))) ∨
    (q=101 ∧ ((p=2 ∧ r=103) ∨ (p=103 ∧ r=2))) ∨
    (r=101 ∧ ((p=2 ∧ q=103) ∨ (p=103 ∧ q=2))) := by
  constructor
  · intro h
    have hlarge := product_large p q r hp.two_le hq.two_le hr.two_le
    have hmain : p*q*r=101*(p+q+r) := h.resolve_right (by omega)
    have hd : 101 ∣ p*q*r := ⟨p+q+r,hmain⟩
    have h101 : Nat.Prime 101 := by decide
    have hd2 := (h101.dvd_mul.mp hd)
    rcases hd2 with hpq|hrr
    · rcases h101.dvd_mul.mp hpq with hpp|hqq
      · have hpeq : p=101 := (Nat.prime_dvd_prime_iff_eq h101 hp).mp hpp |>.symm
        subst p
        exact Or.inl ⟨rfl,two_factors q r hq hr (by
          rw [Nat.mul_assoc] at hmain
          have hh := Nat.eq_of_mul_eq_mul_left (by decide : 0<101) hmain
          omega)⟩
      · have hqeq : q=101 := (Nat.prime_dvd_prime_iff_eq h101 hq).mp hqq |>.symm
        subst q
        exact Or.inr (Or.inl ⟨rfl,two_factors p r hp hr (by
          rw [Nat.mul_comm p 101,Nat.mul_assoc] at hmain
          have hh := Nat.eq_of_mul_eq_mul_left (by decide : 0<101) hmain
          omega)⟩)
    · have hreq : r=101 := (Nat.prime_dvd_prime_iff_eq h101 hr).mp hrr |>.symm
      subst r
      exact Or.inr (Or.inr ⟨rfl,two_factors p q hp hq (by
        rw [Nat.mul_comm (p*q) 101] at hmain
        have hh := Nat.eq_of_mul_eq_mul_left (by decide : 0<101) hmain
        omega)⟩)
  · rintro (⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩|⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩) <;> decide
end LeanMathProofs.Range0051_0100.N0099
#print axioms LeanMathProofs.Range0051_0100.N0099.solution

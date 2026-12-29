import Mathlib
namespace LeanMathProofs.Range1401_1450.N1405
/-- Equivalent compatibility equations for the two prime factors of both semiprimes. -/
def compatible (p q r s : ℕ) : Prop :=
  p+q = 2*(r+s) ∧ 2*r*s = 3*p*q+1
theorem modular_restrictions (p q r s : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (h : compatible p q r s) :
    (p*q)%3 = 2 ∧ (r*s)%3 = 2 ∧ (p*q)%4 = 3 ∧
    ((p%3=1 ∧ q%3=2) ∨ (p%3=2 ∧ q%3=1)) ∧
    ((r%3=1 ∧ s%3=2) ∨ (r%3=2 ∧ s%3=1)) ∧
    ((p%4=1 ∧ q%4=3) ∨ (p%4=3 ∧ q%4=1)) := by
  rcases h with ⟨hadd,hmul⟩
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hr2 := hr.two_le
  have hs2 := hs.two_le
  simp only [Nat.mul_assoc] at hmul
  have hodd : (p*q)%2 = 1 := by omega
  have hrne : r ≠ 2 := by
    intro he
    subst r
    nlinarith [Nat.mul_sub_left_distrib 3 p q,
      Nat.mul_le_mul_left p hq2, Nat.mul_le_mul_left q hp2]
  have hsne : s ≠ 2 := by
    intro he
    subst s
    nlinarith [Nat.mul_le_mul_left p hq2, Nat.mul_le_mul_left q hp2]
  have hro := hr.odd_of_ne_two hrne
  have hso := hs.odd_of_ne_two hsne
  have hrs : (r*s)%2 = 1 := by obtain ⟨k,hk⟩ := hro.mul hso; omega
  have hrs3 : (r*s)%3 = 2 := by omega
  have ph : (p+q)%3 = 0 := by
    have hrsm := Nat.mul_mod r s 3
    have hrsm' : ((r%3)*(s%3))%3 = 2 := hrsm ▸ hrs3
    have hrss : (r+s)%3 = 0 := by
      rw [Nat.add_mod]
      have hrl : r%3 < 3 := Nat.mod_lt _ (by decide)
      have hsl : s%3 < 3 := Nat.mod_lt _ (by decide)
      interval_cases r%3 <;> interval_cases s%3 <;> norm_num at *
    omega
  have hp3 : p%3 ≠ 0 := by
    intro hh
    have hq3 : q%3 = 0 := by omega
    have pe : p=3 := ((Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hh) |>.resolve_left (by decide)).symm
    have qe : q=3 := ((Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero hq3) |>.resolve_left (by decide)).symm
    omega
  have hpq3 : (p*q)%3=2 := by
    rw [Nat.mul_mod]
    have hh := Nat.add_mod p q 3
    rw [ph] at hh
    have hpl : p%3 < 3 := Nat.mod_lt _ (by decide)
    have hql : q%3 < 3 := Nat.mod_lt _ (by decide)
    interval_cases p%3 <;> interval_cases q%3 <;> norm_num at *
  have hpq4 : (p*q)%4=3 := by omega
  have hres (a b m : ℕ) (hm : m=3 ∨ m=4) (h : (a*b)%m=m-1) :
      ((a%m=1 ∧ b%m=m-1) ∨ (a%m=m-1 ∧ b%m=1)) := by
    rcases hm with rfl|rfl
    · rw [Nat.mul_mod] at h
      have ha : a%3 < 3 := Nat.mod_lt _ (by decide)
      have hb : b%3 < 3 := Nat.mod_lt _ (by decide)
      interval_cases a%3 <;> interval_cases b%3 <;> norm_num at *
    · rw [Nat.mul_mod] at h
      have ha : a%4 < 4 := Nat.mod_lt _ (by decide)
      have hb : b%4 < 4 := Nat.mod_lt _ (by decide)
      interval_cases a%4 <;> interval_cases b%4 <;> norm_num at *
  exact ⟨hpq3,hrs3,hpq4,hres p q 3 (Or.inl rfl) hpq3,hres r s 3 (Or.inl rfl) hrs3,hres p q 4 (Or.inr rfl) hpq4⟩
#print axioms modular_restrictions
end LeanMathProofs.Range1401_1450.N1405

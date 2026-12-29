import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
namespace LeanMathProofs.Range0351_0400.N0362
def Valid (p q r : ℕ) : Prop :=
  0<p ∧ 0<q ∧ 0<r ∧ (p.Prime∧q.Prime ∨ p.Prime∧r.Prime ∨ q.Prime∧r.Prime) ∧
  p*q=r*(p+q)
private theorem r_lt (p q r : ℕ) (hp:0<p) (hq:0<q) (hr:0<r)
    (h:p*q=r*(p+q)) : r<p ∧ r<q := by
  constructor
  · by_contra hn
    have h' := Nat.mul_le_mul_right q (show p≤r by omega)
    have hp' : 0<r*p := Nat.mul_pos hr hp
    nlinarith
  · by_contra hn
    have h' := Nat.mul_le_mul_left p (show q≤r by omega)
    have hq' : 0<r*q := Nat.mul_pos hr hq
    nlinarith
private theorem p_dvd_q (p q r : ℕ) (pp : p.Prime) (hr:0<r) (hrp:r<p)
    (h:p*q=r*(p+q)) : p∣q := by
  have hd : p ∣ r*p+r*q := by
    rw [←Nat.mul_add,←h]
    exact dvd_mul_right p q
  have hd' : p∣r*q := (Nat.dvd_add_iff_right (dvd_mul_left p r)).mpr hd
  rcases pp.dvd_mul.mp hd' with hpr|hpq
  · exact False.elim ((Nat.not_lt_of_ge (Nat.le_of_dvd hr hpr)) hrp)
  · exact hpq
private theorem two_prime_pq (p q r : ℕ) (pp:p.Prime) (pq:q.Prime) (hr:0<r)
    (h:p*q=r*(p+q)) : p=2∧q=2∧r=1 := by
  have hrp := (r_lt p q r pp.pos pq.pos hr h).1
  have hpq := p_dvd_q p q r pp hr hrp h
  have he : p=q := (Nat.prime_dvd_prime_iff_eq pp pq).mp hpq
  subst q
  have h2 : p=2*r := Nat.mul_left_cancel pp.pos (by nlinarith : p*p=p*(2*r))
  have hd : 2∣p := ⟨r,h2⟩
  have he' : p=2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two pp).mp hd |>.symm
  omega
private theorem two_prime_pr (p q r : ℕ) (pp:p.Prime) (pr:r.Prime) (hq:0<q)
    (h:p*q=r*(p+q)) : p=3∧q=6∧r=2 := by
  have hrp := (r_lt p q r pp.pos hq pr.pos h).1
  obtain ⟨k,hk⟩ := p_dvd_q p q r pp pr.pos hrp h
  have hpk : p*k=r*(1+k) := by
    apply Nat.mul_left_cancel pp.pos
    rw [hk] at h
    nlinarith
  have hfact : k*(p-r)=r := by
    rw [Nat.mul_sub]
    exact Nat.sub_eq_of_eq_add (by nlinarith)
  have hkd : k∣r := ⟨p-r,hfact.symm⟩
  rcases (Nat.dvd_prime pr).mp hkd with hk1|hkr
  · rw [hk1] at hpk
    have hpd : 2∣p := ⟨r,by nlinarith⟩
    have he : p=2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two pp).mp hpd).symm
    have := pr.two_le
    omega
  · have hpr : p=r+1 := by
      rw [hkr] at hpk
      apply Nat.mul_right_cancel pr.pos
      nlinarith
    have hr2 : r=2 := by
      rcases pr.eq_two_or_odd with he|hmod
      · exact he
      · have hpd : 2∣p := by omega
        have he : p=2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two pp).mp hpd).symm
        have := pr.two_le
        omega
    subst r
    have hk2 : k=2 := by omega
    subst k
    omega
theorem classify (p q r : ℕ) : Valid p q r ↔
    (p=2∧q=2∧r=1)∨(p=3∧q=6∧r=2)∨(p=6∧q=3∧r=2) := by
  constructor
  · rintro ⟨hp,hq,hr,hprime,h⟩
    rcases hprime with ⟨pp,pq⟩|⟨pp,pr⟩|⟨pq,pr⟩
    · exact Or.inl (two_prime_pq p q r pp pq hr h)
    · exact Or.inr (Or.inl (two_prime_pr p q r pp pr hq h))
    · obtain ⟨he1,he2,he3⟩ := two_prime_pr q p r pq pr hp (by simpa [Nat.mul_comm,Nat.add_comm] using h)
      exact Or.inr (Or.inr ⟨he2,he1,he3⟩)
  · rintro (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩) <;> unfold Valid <;> decide
theorem reciprocal (p q r : ℕ) (hp:0<p) (hq:0<q) (hr:0<r)
    (hprime:p.Prime∧q.Prime ∨ p.Prime∧r.Prime ∨ q.Prime∧r.Prime)
    (h:1/(p:ℚ)+1/(q:ℚ)=1/(r:ℚ)) :
    (p=2∧q=2∧r=1)∨(p=3∧q=6∧r=2)∨(p=6∧q=3∧r=2) := by
  have hp' : (p:ℚ)≠0 := by positivity
  have hq' : (q:ℚ)≠0 := by positivity
  have hr' : (r:ℚ)≠0 := by positivity
  field_simp at h
  apply (classify p q r).mp
  refine ⟨hp,hq,hr,hprime,?_⟩
  exact_mod_cast (show (p:ℚ)*q=r*(p+q) by nlinarith)
end LeanMathProofs.Range0351_0400.N0362
#print axioms LeanMathProofs.Range0351_0400.N0362.classify
#print axioms LeanMathProofs.Range0351_0400.N0362.reciprocal

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace LeanMathProofs.Range0101_0150.N0136
private theorem odd_pow_mod2 (p : ℕ) (h : p%2=1) (n : ℕ) : p^n%2=1 := by
  rw [Nat.pow_mod,h]
  simp
private theorem two_case (q : ℕ) (hq : q.Prime)
    (h : 2+q ∣ 2*q+2^2+q^q) : q=2 := by
  have hd : 2+q ∣ q^q := by
    have hh : 2*q+2^2+q^q=(2+q)*2+q^q := by ring
    rw [hh] at h
    exact (Nat.dvd_add_iff_right (show 2+q ∣ (2+q)*2 from ⟨2,rfl⟩)).mpr h
  by_contra hneq
  have hqodd : q%2=1 := by
    have hh := hq.eq_two_or_odd
    rcases hh with he|ho
    · contradiction
    · omega
  have hcop : Nat.Coprime (2+q) q := by
    apply Nat.Coprime.symm
    apply (hq.coprime_iff_not_dvd).mpr
    intro hh
    have hq2 : q∣2 := (Nat.dvd_add_iff_left (dvd_refl q)).mpr hh
    have hle := Nat.le_of_dvd (by decide : 0<2) hq2
    have hlow := hq.two_le
    omega
  have hcop2 : Nat.Coprime (2+q) (q^q) := hcop.pow_right _
  have hh := hcop2.gcd_eq_one
  have he : Nat.gcd (2+q) (q^q)=2+q := Nat.gcd_eq_left hd
  omega
theorem swiss2023_n1 (v : ℕ) :
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p*q+p^p+q^q=(p+q)*v) ↔ v=3 := by
  constructor
  · rintro ⟨p,q,hp,hq,h⟩
    have hdiv : p+q ∣ p*q+p^p+q^q := ⟨v,h⟩
    have he : p=2 ∨ q=2 := by
      by_contra! hh
      have hpo : p%2=1 := by rcases hp.eq_two_or_odd with he|ho <;> omega
      have hqo : q%2=1 := by rcases hq.eq_two_or_odd with he|ho <;> omega
      have hpp := odd_pow_mod2 p hpo p
      have hqq := odd_pow_mod2 q hqo q
      have hpm : p ≡ 1 [MOD 2] := hpo
      have hqm : q ≡ 1 [MOD 2] := hqo
      have hppm : p^p ≡ 1 [MOD 2] := hpp
      have hqqm : q^q ≡ 1 [MOD 2] := hqq
      have hl := ((hpm.mul hqm).add hppm).add hqqm
      have hr := (hpm.add hqm).mul (Nat.ModEq.refl v)
      rw [h] at hl
      have hh := hl.symm.trans hr
      change (1*1+1+1)%2 = ((1+1)*v)%2 at hh
      omega
    rcases he with he|he
    · subst p
      have h := two_case q hq hdiv
      subst q
      omega
    · subst q
      have hh : 2+p ∣ 2*p+2^2+p^p := by
        convert hdiv using 1 <;> ring
      have he := two_case p hp hh
      subst p
      omega
  · intro h
    subst v
    exact ⟨2,2,by decide,by decide,by decide⟩
#print axioms swiss2023_n1
end LeanMathProofs.Range0101_0150.N0136

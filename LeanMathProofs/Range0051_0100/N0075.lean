import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Data.Int.Cast.Lemmas

namespace LeanMathProofs.Range0051_0100.N0075

/-- Swiss MO Second Round 2025 N2.
The source equation is equivalently cleared of the subtraction (avoiding natural truncation).
Source: https://imosuisse.github.io/files/exams/second-round-2025-english.pdf -/
theorem swissMO2025_n2 (a b p : ℕ) (ha : 0<a) (hb : 0<b) (hp : p.Prime) :
    (p:ℤ)*((a:ℤ)+b) = (a:ℤ)^2*(2*(p:ℤ)^2-(p:ℤ)*b+1) ↔ (a=2*p ∧ b=2*p) := by
  constructor
  · intro he
    have hnat : p*(a+b)+a^2*p*b = a^2*(2*p^2+1) := by
      have h' : (p:ℤ)*((a:ℤ)+b)+(a:ℤ)^2*(p:ℤ)*b=(a:ℤ)^2*(2*(p:ℤ)^2+1) := by linarith
      exact_mod_cast h'
    have hdiv : p ∣ a^2*(2*p^2+1) := by
      refine ⟨a+b+a^2*b,?_⟩
      nlinarith
    have hnot : ¬ p ∣ 2*p^2+1 := by
      intro h
      have hz : p ∣ 2*p^2 := ⟨2*p,by ring⟩
      have hu : p ∣ 1 := (Nat.dvd_add_iff_right hz).mpr h
      have hv := Nat.le_of_dvd (by decide : 0<1) hu
      have hv' := hp.two_le
      omega
    have hpa2 : p ∣ a^2 := (hp.dvd_mul.mp hdiv).resolve_right hnot
    have hpa : p ∣ a := by
      rw [pow_two] at hpa2
      exact (hp.dvd_mul.mp hpa2).elim id id
    have hple := Nat.le_of_dvd ha hpa
    have hp2 := hp.two_le
    have hp0 := hp.pos
    have hAz : (0:ℤ)<a := by exact_mod_cast ha
    have hBz : (0:ℤ)<b := by exact_mod_cast hb
    have hPz : (0:ℤ)<p := by exact_mod_cast hp0
    have hP2 : (2:ℤ)≤p := by exact_mod_cast hp2
    have hPlez : (p:ℤ)≤a := by exact_mod_cast hple
    have hble : b≤2*p := by
      by_contra! hgt
      have hh : 2*p+1≤b := by omega
      have hhz : 2*(p:ℤ)+1≤b := by exact_mod_cast hh
      have hprod : 0≤(p:ℤ)*((b:ℤ)-2*(p:ℤ)-1) := mul_nonneg hPz.le (by linarith)
      have hcoef : 2*(p:ℤ)^2-(p:ℤ)*b+1≤0 := by nlinarith
      have hRhs := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (a:ℤ)) hcoef
      have hLhs : 0 < (p:ℤ)*((a:ℤ)+b) := by positivity
      linarith
    have hbge : 2*p≤b := by
      by_contra! hlt
      have hh : b+1≤2*p := by omega
      have hhz : (b:ℤ)+1≤2*(p:ℤ) := by exact_mod_cast hh
      have hprod : 0≤(p:ℤ)*(2*(p:ℤ)-(b:ℤ)-1) :=
        mul_nonneg hPz.le (by linarith)
      have hcoef : (p:ℤ)+1≤2*(p:ℤ)^2-(p:ℤ)*b+1 := by nlinarith
      have hL : (a:ℤ)^2*((p:ℤ)+1)≤(p:ℤ)*((a:ℤ)+b) := by
        calc
          _ ≤ (a:ℤ)^2*(2*(p:ℤ)^2-(p:ℤ)*b+1) :=
            mul_le_mul_of_nonneg_left hcoef (sq_nonneg _)
          _ = _ := he.symm
      have hA : (p:ℤ)*(a:ℤ)≤(a:ℤ)^2 := by
        nlinarith [mul_nonneg hAz.le (sub_nonneg.mpr hPlez)]
      have hB1 : (p:ℤ)^2≤(a:ℤ)^2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hPlez) (show 0≤(a:ℤ)+p by positivity)]
      have hB : 2*(p:ℤ)^2≤(a:ℤ)^2*(p:ℤ) := by
        calc
          2*(p:ℤ)^2 ≤ (p:ℤ)*(p:ℤ)^2 := mul_le_mul_of_nonneg_right hP2 (sq_nonneg _)
          _ = (p:ℤ)^2*(p:ℤ) := by ring
          _ ≤ (a:ℤ)^2*(p:ℤ) := mul_le_mul_of_nonneg_right hB1 hPz.le
      have hC : (p:ℤ)*((b:ℤ)+1)≤2*(p:ℤ)^2 := by
        nlinarith [mul_le_mul_of_nonneg_left hhz hPz.le]
      nlinarith
    have hb2 : b=2*p := by omega
    subst b
    have heq : (a:ℤ)^2-(p:ℤ)*(a:ℤ)-2*(p:ℤ)^2=0 := by ring_nf at he; linarith
    have hfac : ((a:ℤ)+p)*((a:ℤ)-2*p)=0 := by nlinarith
    have hzero := (mul_eq_zero.mp hfac).resolve_left (by positivity)
    exact ⟨by exact_mod_cast sub_eq_zero.mp hzero,rfl⟩
  · rintro ⟨rfl,rfl⟩
    push_cast
    ring

#print axioms swissMO2025_n2
end LeanMathProofs.Range0051_0100.N0075

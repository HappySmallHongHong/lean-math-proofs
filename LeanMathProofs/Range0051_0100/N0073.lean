import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

namespace LeanMathProofs.Range0051_0100.N0073

/-- Swiss MO Second Round 2024 N1.
Source: https://imosuisse.github.io/files/exams/second-round-2024-english.pdf -/
theorem swissMO2024_n1 (a b n : ℕ) (ha : 0<a) (hb : 0<b) (_hn : 0<n) :
    (a ∣ n ∧ b ∣ n ∧ (a+1)*(b+1)=n) ↔
    (a=1 ∧ b=1 ∧ n=4) ∨ (a=1 ∧ b=2 ∧ n=6) ∨
    (a=2 ∧ b=1 ∧ n=6) ∨ (a=2 ∧ b=3 ∧ n=12) ∨
    (a=3 ∧ b=2 ∧ n=12) := by
  constructor
  · rintro ⟨hda,hdb,rfl⟩
    have ha1 : a ∣ b+1 := by
      have hm : a ∣ a*(b+1) := ⟨_, rfl⟩
      have hs : (a+1)*(b+1)=a*(b+1)+(b+1) := by ring
      rw [hs] at hda
      exact (Nat.dvd_add_iff_right hm).mpr hda
    have hb1 : b ∣ a+1 := by
      have hm : b ∣ b*(a+1) := ⟨_, rfl⟩
      have hs : (a+1)*(b+1)=b*(a+1)+(a+1) := by ring
      rw [hs] at hdb
      exact (Nat.dvd_add_iff_right hm).mpr hdb
    have hla := Nat.le_of_dvd (by omega : 0<b+1) ha1
    have hlb := Nat.le_of_dvd (by omega : 0<a+1) hb1
    have hab : a=b ∨ a+1=b ∨ b+1=a := by omega
    rcases hab with rfl | h | h
    · have hd1 : a ∣ 1 := (Nat.dvd_add_iff_right (dvd_refl a)).mpr ha1
      have hl := Nat.le_of_dvd (by decide : 0<1) hd1
      have h1 : a=1 := by omega
      subst a
      norm_num
    · have he : b+1=a+2 := by omega
      rw [he] at ha1
      have hd2 : a ∣ 2 := (Nat.dvd_add_iff_right (dvd_refl a)).mpr ha1
      have hl := Nat.le_of_dvd (by decide : 0<2) hd2
      have hcases : a=1 ∨ a=2 := by omega
      rcases hcases with rfl | rfl
      · have hb2 : b=2 := by omega
        subst b
        norm_num
      · have hb3 : b=3 := by omega
        subst b
        norm_num
    · have he : a+1=b+2 := by omega
      rw [he] at hb1
      have hd2 : b ∣ 2 := (Nat.dvd_add_iff_right (dvd_refl b)).mpr hb1
      have hl := Nat.le_of_dvd (by decide : 0<2) hd2
      have hcases : b=1 ∨ b=2 := by omega
      rcases hcases with rfl | rfl
      · have ha2 : a=2 := by omega
        subst a
        norm_num
      · have ha3 : a=3 := by omega
        subst a
        norm_num
  · rintro (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩) <;> decide

#print axioms swissMO2024_n1
end LeanMathProofs.Range0051_0100.N0073

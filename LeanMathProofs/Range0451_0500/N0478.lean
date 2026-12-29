import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
/-! Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2025/2025FermatContest.html
Q21. Positive integral side lengths a<b<c of a right triangle; area54.
Exactly classify all three sides, using bounds and kernel-checked integer cases. -/
namespace LeanMathProofs.Range0451_0500.N0478
def config (a b c : ℕ) : Prop :=
  0<a ∧ a<b ∧ b<c ∧ a*b=108 ∧ a^2+b^2=c^2
theorem bounds (a b c : ℕ) (h : config a b c) : a≤10 ∧ b≤108 ∧ c≤109 := by
  obtain ⟨ha,hab,hbc,hm,hp⟩:=h
  have hB : b≤108 := by nlinarith [Nat.mul_le_mul_right b (show 1≤a by omega)]
  have hA : a≤10 := by
    by_contra H
    have h1 : 11≤a := by omega
    have h2 : 12≤b := by omega
    nlinarith [Nat.mul_le_mul h1 h2]
  have hC : c≤109 := by
    by_contra H
    have hh : 110≤c := by omega
    nlinarith [Nat.mul_le_mul hA hA,Nat.mul_le_mul hB hB,Nat.mul_le_mul hh hh]
  exact ⟨hA,hB,hC⟩
theorem sides_iff (a b c : ℕ) : config a b c ↔ a=9 ∧ b=12 ∧ c=15 := by
  constructor
  · intro h
    obtain ⟨hA,hB,hC⟩:=bounds a b c h
    obtain ⟨ha,hab,hbc,hm,hp⟩:=h
    interval_cases a
    · have hb : b=108 := by omega
      rw [hb] at hp hbc ⊢
      have hh : c=109 := by omega
      rw [hh] at hp
      norm_num at hp
    · have hb : b=54 := by omega
      rw [hb] at hp hbc ⊢
      have hc : c≥55 := by omega
      nlinarith [Nat.mul_le_mul hc hc]
    · have hb : b=36 := by omega
      rw [hb] at hp hbc ⊢
      have hc : c≥37 := by omega
      nlinarith [Nat.mul_le_mul hc hc]
    · have hb : b=27 := by omega
      rw [hb] at hp hbc ⊢
      have hc : c≥28 := by omega
      nlinarith [Nat.mul_le_mul hc hc]
    · omega
    · have hb : b=18 := by omega
      rw [hb] at hp hbc ⊢
      have hc : c≥19 := by omega
      by_cases hc20 : c≥20
      · nlinarith [Nat.mul_le_mul hc20 hc20]
      · have : c=19 := by omega
        rw [this] at hp
        norm_num at hp
    · omega
    · omega
    · have hb : b=12 := by omega
      rw [hb] at hp ⊢
      have hc : c=15 := by
        by_contra hn
        have hlt : c<15 ∨ 15<c := by omega
        rcases hlt with hh|hh
        · have hc14 : c≤14 := by omega
          nlinarith [Nat.mul_le_mul hc14 hc14]
        · have hc16 : 16≤c := by omega
          nlinarith [Nat.mul_le_mul hc16 hc16]
      simp [hc]
    · omega
  · rintro ⟨rfl,rfl,rfl⟩
    unfold config
    decide
#print axioms bounds
#print axioms sides_iff
end LeanMathProofs.Range0451_0500.N0478

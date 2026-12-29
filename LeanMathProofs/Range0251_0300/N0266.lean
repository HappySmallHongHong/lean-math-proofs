import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic
namespace LeanMathProofs.Range0251_0300.N0266
def five (p : ℕ) : Prop := p.Prime ∧ (p+2).Prime ∧ (p+6).Prime ∧ (p+8).Prime ∧ (p+12).Prime
theorem solution :
    (∃ a b c : ℕ, a<b ∧ b<c ∧ c<200 ∧ five a ∧ five b ∧ five c) ∧
      (∀ q : ℕ, (five q ∧ (q+14).Prime) ↔ q=5) := by
  constructor
  · exact ⟨5,11,101,by decide,by decide,by decide,by unfold five; decide,by unfold five; decide,by unfold five; decide⟩
  · intro q
    constructor
    · rintro ⟨⟨h0,h2,h6,h8,h12⟩,h14⟩
      have h : q≤5 := by
        by_contra hq
        have hgtq : 5<q := by omega
        have bad (n : ℕ) (hn : n.Prime) (hgt : 5<n) : n%5≠0 := by
          intro he
          have hd : 5∣n := Nat.dvd_of_mod_eq_zero he
          have hh := (Nat.dvd_prime hn).mp hd
          omega
        have b0 := bad q h0 hgtq
        have b2 := bad (q+2) h2 (by omega)
        have b6 := bad (q+6) h6 (by omega)
        have b8 := bad (q+8) h8 (by omega)
        have b14 := bad (q+14) h14 (by omega)
        omega
      interval_cases q <;> norm_num [Nat.prime_def_lt] at *
    · rintro rfl
      unfold five
      decide
#print axioms solution
end LeanMathProofs.Range0251_0300.N0266

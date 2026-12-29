import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic
namespace LeanMathProofs.Range0851_0900.N0889
/-- Positivity of the fraction is exactly x>y, divisibility models integrality. -/
def Good (x y : ℕ) : Prop :=
  0<y ∧ y<x ∧ Nat.Coprime x y ∧ (x-y)∣y*(x+y)

theorem classification (x y : ℕ) :
    Good x y ↔ 0<y ∧ (x=y+1 ∨ x=y+2 ∧ y%2=1) := by
  constructor
  · rintro ⟨hy,hxy,hcop,hd⟩
    let d := x-y
    have hxd : x=d+y := by omega
    have hcopd : Nat.Coprime d y := by
      rw [hxd,Nat.coprime_add_self_left] at hcop
      exact hcop
    have hdiv : d∣2*y^2 := by
      have h1 : d∣y*d := dvd_mul_left d y
      have h2 : d∣y*(x+y) := hd
      have he : y*(x+y)=y*d+2*y^2 := by rw [hxd]; ring
      rw [he] at h2
      have h3 := Nat.dvd_sub h2 h1
      simpa using h3
    have h2 : d∣2 := (hcopd.pow_right 2).dvd_of_dvd_mul_left (by simpa [mul_comm] using hdiv)
    rcases (Nat.dvd_prime Nat.prime_two).mp h2 with h1|h2
    · exact ⟨hy,Or.inl (by omega)⟩
    · exact ⟨hy,Or.inr ⟨by omega,by
        have hh : Nat.Coprime 2 y := by simpa [h2] using hcopd
        rw [Nat.prime_two.coprime_iff_not_dvd] at hh
        omega⟩⟩
  · rintro ⟨hy,h1|⟨h2,ho⟩⟩
    · subst x
      refine ⟨hy,by omega,?_,?_⟩
      · rw [Nat.add_comm y 1,Nat.coprime_add_self_left]; exact Nat.coprime_one_left y
      · simp
    · subst x
      have hc : Nat.Coprime 2 y := (Nat.prime_two.coprime_iff_not_dvd).mpr (by omega)
      refine ⟨hy,by omega,?_,?_⟩
      · rw [Nat.add_comm y 2,Nat.coprime_add_self_left]; exact hc
      · have h : y*(y+2+y)=2*(y*(y+1)) := by ring
        rw [show y+2-y=2 by omega,h]
        exact dvd_mul_right _ _
#print axioms classification
end LeanMathProofs.Range0851_0900.N0889

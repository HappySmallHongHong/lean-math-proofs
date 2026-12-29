import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace LeanMathProofs.Range0001_0050.N0007

/-- Cubing on the integers is injective. -/
private theorem cube_injective : Function.Injective (fun x : ℤ => x ^ 3) := by
  intro x y h
  change x ^ 3 = y ^ 3 at h
  have hprod : (x-y)*(x^2+x*y+y^2) = 0 := by
    calc
      (x-y)*(x^2+x*y+y^2) = x^3-y^3 := by ring
      _ = 0 := sub_eq_zero.mpr h
  rcases mul_eq_zero.mp hprod with hxy | hquad
  · exact sub_eq_zero.mp hxy
  · have hs : (x-y)^2 = 0 := by
      have hh := sq_nonneg (x+y)
      have hn := sq_nonneg (x-y)
      nlinarith
    have hs' : (x-y)*(x-y)=0 := by simpa [pow_two] using hs
    rcases mul_eq_zero.mp hs' with hxy | hxy <;> exact sub_eq_zero.mp hxy

/-- CJMO 2025 J1, first-term/common-difference form.
    Source: https://cms.math.ca/wp-content/uploads/2025/03/CJMO2025-problems.pdf
    The set counts cube VALUES, not merely a set of indices. -/
theorem cjmo_2025_j1 (a d : ℤ) (hd : d ≠ 0) (h : ∃ m : ℕ, a+(m:ℤ)*d=1) :
    {x : ℤ | (∃ n : ℕ, x=a+(n:ℤ)*d) ∧ (∃ z : ℤ, x=z^3)}.Infinite := by
  rcases h with ⟨m, hm⟩
  let f : ℕ → ℤ := fun t => (1+(t:ℤ)*d)^3
  have hfinj : Function.Injective f := by
    intro i j hij
    have heq : 1+(i:ℤ)*d = 1+(j:ℤ)*d := cube_injective hij
    have hp : ((i:ℤ)-(j:ℤ))*d=0 := by
      calc
        ((i:ℤ)-(j:ℤ))*d = (1+(i:ℤ)*d)-(1+(j:ℤ)*d) := by ring
        _ = 0 := sub_eq_zero.mpr heq
    have hi : (i:ℤ)=(j:ℤ) := sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right hd)
    exact_mod_cast hi
  refine (Set.infinite_range_of_injective hfinj).mono ?_
  rintro x ⟨t, rfl⟩
  let s : ℤ := (t:ℤ)
  let L : ℤ := s*(s^2*d^2+3*s*d+3)
  have hnonneg : 0 ≤ s^2*d^2+3*s*d+3 := by
    nlinarith [sq_nonneg (2*s*d+3)]
  have hL : 0 ≤ L := mul_nonneg (by dsimp [s]; positivity) hnonneg
  refine ⟨⟨m+L.toNat, ?_⟩, ⟨1+(t:ℤ)*d, rfl⟩⟩
  change (1+s*d)^3 = a + ((m+L.toNat:ℕ):ℤ)*d
  rw [Nat.cast_add, Int.toNat_of_nonneg hL]
  calc
    (1+s*d)^3 = 1+L*d := by dsimp [L]; ring
    _ = a+((m:ℤ)+L)*d := by rw [← hm]; ring

#print axioms cjmo_2025_j1
end LeanMathProofs.Range0001_0050.N0007

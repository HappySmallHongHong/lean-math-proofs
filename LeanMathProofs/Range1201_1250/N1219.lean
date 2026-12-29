import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic

/-! Călugăreanu, Rings whose units commute with nilpotent elements (2018),
Mathematica 60(83), Proposition 5.2, p.125. https://www.math.ubbcluj.ro/~mathjour/fulltext/2018-2/calugareanu.pdf#page=7
Reduced iff units commute with nilpotents and aUa=0 forces a=0. -/
namespace LeanMathProofs.Range1201_1250.N1219
def Uni (R : Type*) [Ring R] := ∀ (u : Rˣ) (a : R), IsNilpotent a → (u:R)*a=a*(u:R)
def UnitSemiprime (R : Type*) [Ring R] := ∀ a : R, (∀ u : Rˣ, a*(u:R)*a=0) → a=0

theorem equivalence {R : Type*} [Ring R] :
    IsReduced R ↔ UnitSemiprime R ∧ Uni R := by
  constructor
  · intro H
    letI : IsReduced R := H
    constructor
    · intro a ha
      exact IsNilpotent.eq_zero ⟨2, by simpa [pow_two] using ha 1⟩
    · intro u a ha
      rw [ha.eq_zero,mul_zero,zero_mul]
  · rintro ⟨hS,hU⟩
    apply (isReduced_iff_pow_one_lt 2 (by decide)).2
    intro a ha
    have hn : IsNilpotent a := ⟨2,ha⟩
    apply hS a
    intro u
    rw [← hU u a hn,mul_assoc,←pow_two,ha,mul_zero]

#print axioms equivalence
end LeanMathProofs.Range1201_1250.N1219

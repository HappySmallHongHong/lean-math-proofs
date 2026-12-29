import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic

/-! Abu-Khuzam, Bell, Yaqub, Structure of rings with a condition on zero divisors,
Scientiae Mathematicae Japonicae Online 4 (2001), 805–810, Theorem 5(iv).
https://www.jams.jp/scm/contents/Vol-4-9/4-86.pdf#page=3
Unital nontrivial D-ring: every element annihilating a nonzero element, on
either side, is nilpotent. A von Neumann regular D-ring is a division ring.
We express the division-ring conclusion by existence of two-sided inverses. -/
namespace LeanMathProofs.Range1101_1150.N1104

variable {R : Type*} [Ring R]

def DRing : Prop :=
  ∀ x y : R, y ≠ 0 → (x*y = 0 ∨ y*x = 0) → IsNilpotent x

theorem idempotent_trivial (hd : DRing (R := R)) {e : R} (he : e*e=e) :
    e=0 ∨ e=1 := by
  by_cases h : e=1
  · exact Or.inr h
  · have hn : 1-e ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    have hzero : e*(1-e)=0 := by rw [mul_sub,mul_one,he,sub_self]
    exact Or.inl (IsIdempotentElem.eq_zero_of_isNilpotent he
      (hd e (1-e) hn (Or.inl hzero)))

theorem regular_D_ring_inverses (hd : DRing (R := R))
    (hr : ∀ a : R, ∃ x : R, a*x*a=a) :
    ∀ a : R, a≠0 → ∃ x : R, a*x=1 ∧ x*a=1 := by
  intro a ha
  obtain ⟨x,hx⟩ := hr a
  have h1 : (a*x)*(a*x)=a*x := by calc
    _ = (a*x*a)*x := by noncomm_ring
    _ = _ := by rw [hx]
  have h2 : (x*a)*(x*a)=x*a := by calc
    _ = x*(a*x*a) := by noncomm_ring
    _ = _ := by rw [hx]
  refine ⟨x, ?_, ?_⟩
  · rcases idempotent_trivial hd h1 with h|h
    · apply False.elim; apply ha; rw [← hx,h,zero_mul]
    · exact h
  · rcases idempotent_trivial hd h2 with h|h
    · apply False.elim; apply ha; calc
        a = a*(x*a) := by rw [← mul_assoc,hx]
        _ = 0 := by rw [h,mul_zero]
    · exact h

#print axioms idempotent_trivial
#print axioms regular_D_ring_inverses
end LeanMathProofs.Range1101_1150.N1104

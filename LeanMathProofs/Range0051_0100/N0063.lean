import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Int.Cast.Lemmas

namespace LeanMathProofs.Range0051_0100.N0063

private theorem bounded (x y : ℤ) (h : 2*x^4-7*x*y+2*y^4=4052) :
    -6≤x ∧ x≤6 := by
  have hx : x≤-7 ∨ 7≤x ∨ (-6≤x ∧ x≤6) := by omega
  rcases hx with hl|hr|hmid
  · have h49 : 49≤x^2 := by
      have hp : 0≤(-x-7)*(-x+7) := mul_nonneg (by omega) (by omega)
      nlinarith
    have hp : 0≤(x^2-49)*(4*x^2+189) := mul_nonneg (by omega) (by positivity)
    nlinarith [sq_nonneg (x-y), sq_nonneg (y^2-1), sq_nonneg y]
  · have h49 : 49≤x^2 := by
      have hp : 0≤(x-7)*(x+7) := mul_nonneg (by omega) (by omega)
      nlinarith
    have hp : 0≤(x^2-49)*(4*x^2+189) := mul_nonneg (by omega) (by positivity)
    nlinarith [sq_nonneg (x-y), sq_nonneg (y^2-1), sq_nonneg y]
  · exact hmid

private def sols (x y : ℤ) : Prop :=
  (x=-6 ∧ y=5) ∨ (x=-5 ∧ y=6) ∨ (x=5 ∧ y=-6) ∨ (x=6 ∧ y=-5)

private instance (x y : ℤ) : Decidable (sols x y) := by unfold sols; infer_instance

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
private theorem certificate : ∀ i j : Fin 13,
    2*((i.val:ℤ)-6)^4-7*((i.val:ℤ)-6)*((j.val:ℤ)-6)+2*((j.val:ℤ)-6)^4=4052 ↔
    sols ((i.val:ℤ)-6) ((j.val:ℤ)-6) := by decide

/-- Mathematical Reflections 2026, issue 2 J729. The original equation is multiplied
by two to avoid any truncating division. All possible solutions are listed.
Source: https://www.awesomemath.org/wp-pdf-files/math-reflections/mr-2026-02/mr_2_2026_problems.pdf -/
theorem mr2026_j729 (x y : ℤ) :
    2*x^4-7*x*y+2*y^4=4052 ↔
    (x=-6 ∧ y=5) ∨ (x=-5 ∧ y=6) ∨ (x=5 ∧ y=-6) ∨ (x=6 ∧ y=-5) := by
  constructor
  · intro h
    have hx := bounded x y h
    have hswap : 2*y^4-7*y*x+2*x^4=4052 := by nlinarith
    have hy := bounded y x hswap
    let i : Fin 13 := ⟨(x+6).toNat,by omega⟩
    let j : Fin 13 := ⟨(y+6).toNat,by omega⟩
    have hi : (i.val:ℤ)-6=x := by dsimp [i]; omega
    have hj : (j.val:ℤ)-6=y := by dsimp [j]; omega
    have hc := certificate i j
    rw [hi,hj] at hc
    exact hc.mp h
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide

#print axioms mr2026_j729
end LeanMathProofs.Range0051_0100.N0063

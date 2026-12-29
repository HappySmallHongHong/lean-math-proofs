import Mathlib.Tactic
/-! Andy Liu, Selected Problems from Spring 2017 Tournament, Mathematics
Competitions 30(1) (2017), P1 p60, https://www.wfnmc.org/Journal%202017%201.pdf#page=65 .
Two monic quadratic repeated-root conditions, complete intersection classification. -/
namespace LeanMathProofs.Range1051_1100.N1092
theorem classification (r p q : ℝ) :
    (q=(p-r)^2 ∧ p^2=4*q) ↔
      (p=2*r ∧ q=r^2) ∨ (p=2*r/3 ∧ q=r^2/9) := by
  constructor
  · rintro ⟨hq,hp⟩
    have hh : (p-2*r)*(3*p-2*r)=0 := by nlinarith
    rcases mul_eq_zero.mp hh with h|h
    · left
      have he : p=2*r := by linarith
      exact ⟨he,by rw [he] at hq; nlinarith⟩
    · right
      have he : p=2*r/3 := by linarith
      exact ⟨he,by rw [he] at hq; nlinarith⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> constructor <;> ring

theorem exists_point (r : ℝ) : ∃ p q : ℝ, q=(p-r)^2 ∧ ∃ t : ℝ, ∀ x : ℝ, x^2+p*x+q=(x-t)^2 := by
  refine ⟨2*r,r^2,by ring,-r,?_⟩
  intro x; ring
#print axioms classification
#print axioms exists_point
end LeanMathProofs.Range1051_1100.N1092

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
/-! COMC 2014 C4 (a,b) p.9, https://cms.math.ca/wp-content/uploads/2024/06/comc2014-official-solutions-en.pdf#page=9.
Finite sum of squares of actual real-coefficient polynomials, expressed by pointwise evaluation. -/
namespace LeanMathProofs.Range0851_0900.N0871
open Polynomial Finset
def SOS (f : ℝ → ℝ) : Prop :=
  ∃ n : ℕ, ∃ p : Fin n → Polynomial ℝ, ∀ x : ℝ, f x = ∑ i, ((p i).eval x)^2
private theorem nonneg {f : ℝ→ℝ} (h : SOS f) (x : ℝ) : 0≤f x := by
  obtain ⟨n,p,hp⟩ := h
  rw [hp]
  exact sum_nonneg (fun _ _ => sq_nonneg _)
theorem part_a (a : ℝ) : SOS (fun x => x^2+4*x+a) ↔ 4≤a := by
  constructor
  · intro h
    have hn := nonneg h (-2)
    linarith
  · intro ha
    refine ⟨2,fun i => if i=0 then X+C 2 else C (Real.sqrt (a-4)),?_⟩
    intro x
    simp [Fin.sum_univ_two]
    nlinarith [Real.sq_sqrt (sub_nonneg.mpr ha)]
theorem part_b (a : ℝ) : SOS (fun x => x^4+2*x^3+(a-7)*x^2+(4-2*a)*x+a) ↔ 4≤a := by
  constructor
  · intro h
    have hn := nonneg h (-2)
    linarith
  · intro ha
    refine ⟨2,fun i => if i=0 then (X-C 1)*(X+C 2) else C (Real.sqrt (a-4))*(X-C 1),?_⟩
    intro x
    simp [Fin.sum_univ_two]
    have hs := Real.sq_sqrt (sub_nonneg.mpr ha)
    simp only [mul_pow,hs]
    ring
#print axioms part_a
#print axioms part_b
end LeanMathProofs.Range0851_0900.N0871

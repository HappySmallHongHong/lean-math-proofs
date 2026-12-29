import Mathlib.Tactic
import Mathlib.Data.Real.Sqrt
namespace LeanMathProofs.Range1251_1300.N1259
/-- Mathematics 14 (2026), 2209, Proposition 6: arbitrary finite residuals
can all be absorbed by one constant non-negative profile if coefficients are positive.
No symmetry or sign constraint on the residual array is needed. -/
theorem constant_profile {ι : Type*} [Fintype ι] [Nonempty ι]
    (V c : ι → ℝ) (hc : ∀ i,0<c i) :
    ∃ r : ℝ, 0≤r ∧ ∀ i,V i≤c i*(2*r*r) := by
  classical
  let M := Finset.univ.sup' Finset.univ_nonempty (fun i => max 0 (V i/c i))
  have hm (i : ι) : max 0 (V i/c i)≤M :=
    Finset.le_sup' (fun i => max 0 (V i/c i)) (Finset.mem_univ i)
  obtain ⟨i⟩ := (inferInstance : Nonempty ι)
  have hM : 0≤M := (le_max_left _ _).trans (hm i)
  refine ⟨Real.sqrt (M/2),Real.sqrt_nonneg _,?_⟩
  intro j
  have hs := Real.sq_sqrt (show 0≤M/2 by positivity)
  have he : 2*Real.sqrt (M/2)*Real.sqrt (M/2)=M := by nlinarith
  rw [he]
  have h := (le_max_right 0 (V j/c j)).trans (hm j)
  have hh := (div_le_iff₀ (hc j)).1 h
  simpa [mul_comm] using hh
#print axioms constant_profile
end LeanMathProofs.Range1251_1300.N1259

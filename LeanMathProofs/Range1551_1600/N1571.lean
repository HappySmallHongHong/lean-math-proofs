import Mathlib
open BigOperators
namespace LeanMathProofs.Range1551_1600.N1571
theorem encounterMoment {ι : Type*} (s : Finset ι) (x : ι → ℝ) (N : ℝ)
    (hN : N ≠ 0) (hN' : N-1 ≠ 0) :
    N/(N-1)*(1-∑ i ∈ s,(x i/N)^2) =
      (N^2-∑ i ∈ s,(x i)^2)/(N*(N-1)) := by
  have hs : ∑ i ∈ s,(x i/N)^2 = (∑ i ∈ s,(x i)^2)/N^2 := by
    simp_rw [div_pow]
    rw [Finset.sum_div]
  rw [hs]
  field_simp
  ring
theorem twoSpeciesBound (a b : ℝ) (ha : 0≤a) (hb : 0≤b) (h : 1<a+b) :
    0 ≤ 2*a*b/((a+b)*(a+b-1)) ∧
    2*a*b/((a+b)*(a+b-1)) ≤ (a+b)/(2*(a+b-1)) := by
  have hp : 0<a+b-1 := by linarith
  have hp' : 0<a+b := by linarith
  have hd : 0<(a+b)*(a+b-1) := mul_pos hp' hp
  refine ⟨div_nonneg (by positivity) hd.le, ?_⟩
  apply (div_le_div_iff₀ hd (mul_pos (by norm_num) hp)).mpr
  have he : 0 ≤ (a-b)^2*(a+b-1) := by positivity
  nlinarith
#print axioms encounterMoment
#print axioms twoSpeciesBound
end LeanMathProofs.Range1551_1600.N1571

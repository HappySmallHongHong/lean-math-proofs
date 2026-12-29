import Mathlib.Tactic
import Mathlib.Data.Real.Sqrt
namespace LeanMathProofs.Range1251_1300.N1260
variable {ι : Type*} [Fintype ι] [Nonempty ι]
noncomputable def rowMax (A : ι → ι → ℝ) (i : ι) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (A i)
noncomputable def profile (A : ι → ι → ℝ) (i : ι) : ℝ := Real.sqrt (rowMax A i / 2)
/-- Mathematics 14 (2026), 2209, Proposition 5: finite symmetric residual table. -/
theorem guarantee (A : ι → ι → ℝ) (ha : ∀ i k, 0 ≤ A i k)
    (hs : ∀ i k, A i k=A k i) (i k : ι) :
    A i k ≤ 2*profile A i*profile A k := by
  classical
  have h1 : A i k ≤ rowMax A i := Finset.le_sup' (A i) (Finset.mem_univ k)
  have h2 : A i k ≤ rowMax A k := by
    rw [hs i k]; exact Finset.le_sup' (A k) (Finset.mem_univ i)
  have hb1 : 0 ≤ rowMax A i := (ha i k).trans h1
  have hb2 : 0 ≤ rowMax A k := (ha i k).trans h2
  have hsq1 := Real.sq_sqrt (show 0≤rowMax A i/2 by positivity)
  have hsq2 := Real.sq_sqrt (show 0≤rowMax A k/2 by positivity)
  have hp := mul_le_mul h1 h2 (ha i k) hb1
  unfold profile
  apply (sq_le_sq₀ (ha i k) (by positivity)).1
  calc
    _ ≤ rowMax A i * rowMax A k := by simpa [pow_two] using hp
    _ = (2*Real.sqrt (rowMax A i/2)*Real.sqrt (rowMax A k/2))^2 := by
      rw [mul_pow,mul_pow,hsq1,hsq2]; ring
theorem sampled (A : ι → ι → ℝ) (ha : ∀ i k, 0 ≤ A i k)
    (hs : ∀ i k, A i k=A k i) (i k : ι) (c V : ℝ)
    (hc : 0≤c) (hV : V≤c*A i k) :
    V≤c*(2*profile A i*profile A k) :=
  hV.trans (mul_le_mul_of_nonneg_left (guarantee A ha hs i k) hc)
#print axioms guarantee
#print axioms sampled
end LeanMathProofs.Range1251_1300.N1260

import Mathlib
/-! Došlić–Stevanović–Vukičević DML16 pp88–93 Theorem3.1, Eqs1–2 and p90. Exact source normalized Zagreb/spectral ratio for p=3 and q=3k; strict threshold k≥50 and k=49 failure, conditional on graph-derived source spectral expression. -/
namespace LeanMathProofs.Range1851_1900.N1892
noncomputable def D (k : ℝ) :=
  2*(k+1)*(5*k+3)/((2*k+1)*(2*k+3+Real.sqrt (12*k+9)))
theorem reduction (k : ℝ) (hk : 0≤k) :
    2 < D k ↔ k^2 > (2*k+1)*Real.sqrt (12*k+9) := by
  unfold D
  have hpos : 0<(2*k+1)*(2*k+3+Real.sqrt (12*k+9)) := by positivity
  rw [lt_div_iff₀ hpos]
  constructor <;> intro h <;> nlinarith
theorem squared_gap (k : ℝ) (hk : 0≤k) :
    2<D k ↔ 0<k^4-(2*k+1)^2*(12*k+9) := by
  rw [reduction k hk]
  have hs:=Real.sq_sqrt (by positivity : 0≤12*k+9)
  have hL : 0≤k^2 := sq_nonneg _
  have hR : 0≤(2*k+1)*Real.sqrt (12*k+9) := by positivity
  have hz : ((2*k+1)*Real.sqrt (12*k+9))^2=(2*k+1)^2*(12*k+9) := by rw [mul_pow,hs]
  constructor <;> intro h <;> nlinarith
theorem threshold (k : ℝ) (hk : 50≤k) : 2<D k := by
  rw [squared_gap k (by linarith)]
  have z : k^4-(2*k+1)^2*(12*k+9)=(k-50)^4+152*(k-50)^3+7716*(k-50)^2+131552*(k-50)+37591 := by ring
  rw [z]
  have h : 0≤k-50 := by linarith
  positivity
theorem prior49 : ¬ 2<D 49 := by rw [squared_gap 49 (by norm_num)];norm_num
theorem source_parameters : (3+1)*(3*50+1)=604 ∧ (3+1)*(3+2*(3*50))=1212 := by decide
#print axioms LeanMathProofs.Range1851_1900.N1892.reduction
#print axioms LeanMathProofs.Range1851_1900.N1892.squared_gap
#print axioms LeanMathProofs.Range1851_1900.N1892.threshold
#print axioms LeanMathProofs.Range1851_1900.N1892.prior49
#print axioms LeanMathProofs.Range1851_1900.N1892.source_parameters
end LeanMathProofs.Range1851_1900.N1892

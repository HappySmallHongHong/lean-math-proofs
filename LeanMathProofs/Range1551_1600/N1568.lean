import Mathlib
namespace LeanMathProofs.Range1551_1600.N1568
def crps (a b y p : ℝ) := (1-p)*|y-a|+p*|y-b|-p*(1-p)*(b-a)
theorem interiorGap (a b y p : ℝ) (hab : a<b) (hy : a≤y) (hy' : y≤b) :
    crps a b y p - crps a b y ((y-a)/(b-a)) =
      (b-a) * (p-(y-a)/(b-a))^2 := by
  unfold crps
  rw [abs_of_nonneg (sub_nonneg.mpr hy), abs_of_nonpos (sub_nonpos.mpr hy')]
  field_simp [ne_of_gt (sub_pos.mpr hab)]
  ring
theorem interiorOptimal (a b y p : ℝ) (hab : a<b) (hy : a≤y) (hy' : y≤b) :
    0≤(y-a)/(b-a) ∧ (y-a)/(b-a)≤1 ∧
    crps a b y ((y-a)/(b-a)) ≤ crps a b y p := by
  refine ⟨div_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hab.le), ?_, ?_⟩
  · apply (div_le_iff₀ (sub_pos.mpr hab)).mpr
    linarith
  · have hg := interiorGap a b y p hab hy hy'
    have hn := mul_nonneg (sub_nonneg.mpr hab.le) (sq_nonneg (p-(y-a)/(b-a)))
    linarith
theorem leftEndpointOptimal (a b y p : ℝ) (hab : a<b) (hy : y≤a) :
    crps a b y p - crps a b y 0=(b-a)*p^2 := by
  unfold crps
  rw [abs_of_nonpos (sub_nonpos.mpr hy),abs_of_nonpos (sub_nonpos.mpr (hy.trans hab.le))]
  ring
theorem rightEndpointOptimal (a b y p : ℝ) (hab : a<b) (hy : b≤y) :
    crps a b y p-crps a b y 1=(b-a)*(1-p)^2 := by
  unfold crps
  rw [abs_of_nonneg (sub_nonneg.mpr (hab.le.trans hy)),abs_of_nonneg (sub_nonneg.mpr hy)]
  ring
#print axioms interiorGap
#print axioms interiorOptimal
#print axioms leftEndpointOptimal
#print axioms rightEndpointOptimal
end LeanMathProofs.Range1551_1600.N1568

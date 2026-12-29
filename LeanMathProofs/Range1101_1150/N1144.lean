import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
/-! Lin (1989), A Concordance Correlation Coefficient to Evaluate
Reproducibility, DOI10.2307/2532051. Two paired observations per method
with equal weight, nonconstant measurements; exact population moments. -/
noncomputable section
namespace LeanMathProofs.Range1101_1150.N1144
structure Pair where
  m : ℝ
  n : ℝ
  a : ℝ
  b : ℝ
  nonzero : a^2+b^2>0
def denom (P : Pair) := P.a^2+P.b^2+(P.m-P.n)^2
def ccc (P : Pair) := 2*P.a*P.b/denom P
theorem denomPos (P : Pair) : 0<denom P := by
  unfold denom
  linarith [P.nonzero,sq_nonneg (P.m-P.n)]
theorem bounds (P : Pair) : -1≤ccc P ∧ ccc P≤1 := by
  unfold ccc
  constructor
  · apply (le_div_iff₀ (denomPos P)).2
    unfold denom
    nlinarith [sq_nonneg (P.a+P.b),sq_nonneg (P.m-P.n)]
  · apply (div_le_iff₀ (denomPos P)).2
    unfold denom
    nlinarith [sq_nonneg (P.a-P.b),sq_nonneg (P.m-P.n)]
theorem perfectAgreement (P : Pair) : ccc P=1 ↔ P.a=P.b ∧ P.m=P.n := by
  unfold ccc
  rw [div_eq_iff (denomPos P).ne']
  unfold denom
  constructor
  · intro h
    have h₁ : (P.a-P.b)^2=0 := by nlinarith [sq_nonneg (P.a-P.b),sq_nonneg (P.m-P.n)]
    have h₂ : (P.m-P.n)^2=0 := by nlinarith [sq_nonneg (P.a-P.b),sq_nonneg (P.m-P.n)]
    constructor <;> nlinarith
  · rintro ⟨h,k⟩
    rw [h,k]
    ring
def model : Pair := ⟨0,2,1,1,by norm_num⟩
theorem shiftedModel : ccc model=1/3 := by norm_num [ccc,denom,model]
#print axioms bounds
#print axioms perfectAgreement
#print axioms model
#print axioms shiftedModel
end LeanMathProofs.Range1101_1150.N1144

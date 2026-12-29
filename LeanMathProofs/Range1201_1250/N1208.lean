import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Moran (1950), Biometrika 37, 17–23, global spatial autocorrelation
statistic; exact centered observations on three sites along an unweighted
undirected path. The spatial weights sum to four (two directed entries per
edge). We prove a sharp range for this topology, not a distributional test. -/
namespace LeanMathProofs.Range1201_1250.N1208
noncomputable section
structure Pattern where
  a : ℝ
  b : ℝ
  c : ℝ
  centered : a+b+c = 0
  nonconstant : 0 < a^2+b^2+c^2

def moran (p : Pattern) : ℝ :=
  (3/4 : ℝ)*(2*p.a*p.b+2*p.b*p.c)/(p.a^2+p.b^2+p.c^2)

theorem path_formula (p : Pattern) :
    moran p = -(3/2 : ℝ)*p.b^2/(p.a^2+p.b^2+p.c^2) := by
  unfold moran
  congr 1
  nlinarith [congrArg (fun z => p.b*z) p.centered]

theorem path_range (p : Pattern) : -1 ≤ moran p ∧ moran p ≤ 0 := by
  rw [path_formula]
  have hb : p.b = -(p.a+p.c) := by linarith [p.centered]
  constructor
  · apply (le_div_iff₀ p.nonconstant).mpr
    nlinarith [sq_nonneg (p.a-p.c), congrArg (fun z => z^2) hb]
  · exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg p.b]) p.nonconstant.le

def low : Pattern := ⟨-1,2,-1,by norm_num,by norm_num⟩
def high : Pattern := ⟨-1,0,1,by norm_num,by norm_num⟩

theorem sharp : moran low = -1 ∧ moran high = 0 := by
  norm_num [moran,low,high]

#print axioms path_formula
#print axioms path_range
#print axioms sharp
end
end LeanMathProofs.Range1201_1250.N1208

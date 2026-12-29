import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Färe, Grosskopf, Norris and Zhang, AER 84 (1994), 66–83.
Output-oriented Malmquist index and its efficiency-change and technological-
change factors. Four strictly positive output distances between observed
input/output bundles and two period technologies; no estimation algorithm
or DEA production assumptions claimed. -/
namespace LeanMathProofs.Range1201_1250.N1206
noncomputable section
structure Distances where
  d00 : ℝ
  d01 : ℝ
  d10 : ℝ
  d11 : ℝ
  h00 : 0 < d00
  h01 : 0 < d01
  h10 : 0 < d10
  h11 : 0 < d11
def malmquist (d : Distances) := Real.sqrt ((d.d01/d.d00)*(d.d11/d.d10))
def efficiency (d : Distances) := d.d11/d.d00
def technical (d : Distances) := Real.sqrt ((d.d01/d.d11)*(d.d00/d.d10))

theorem decomposition (d : Distances) : malmquist d = efficiency d * technical d := by
  have he : 0 ≤ efficiency d := le_of_lt (div_pos d.h11 d.h00)
  have h1 : 0 ≤ (d.d01/d.d00)*(d.d11/d.d10) :=
    mul_nonneg (div_nonneg d.h01.le d.h00.le) (div_nonneg d.h11.le d.h10.le)
  have h2 : 0 ≤ (d.d01/d.d11)*(d.d00/d.d10) :=
    mul_nonneg (div_nonneg d.h01.le d.h11.le) (div_nonneg d.h00.le d.h10.le)
  unfold malmquist technical
  rw [← Real.sqrt_sq he, ← Real.sqrt_mul (sq_nonneg (efficiency d))]
  congr 1
  unfold efficiency
  field_simp [ne_of_gt d.h00,ne_of_gt d.h10,ne_of_gt d.h11]
  ring

def model : Distances := ⟨1,4,1,4,by norm_num,by norm_num,by norm_num,by norm_num⟩
theorem model_change : efficiency model = 4 ∧ technical model = 1 := by
  norm_num [efficiency,technical,model]

#print axioms decomposition
#print axioms model_change
end
end LeanMathProofs.Range1201_1250.N1206

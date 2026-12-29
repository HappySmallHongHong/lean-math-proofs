import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-! Independent source-local correction to Scientific Reports 12:8285 (2022),
DOI https://doi.org/10.1038/s41598-022-11768-7 Table 3, FGM row, PDF p13.
The printed formula omits the multiplicative u*v, violating grounding.
The standard corrected family satisfies the boundary and rectangle conditions.
Public Lean prior for standard FGM: https://corrram.github.io/copula/handbook/families/
This is a checked editorial correction, not a main novelty candidate or a
statement about the paper's actual empirical computations. -/
noncomputable section
namespace LeanMathProofs.Corrections.C0021
structure Copula where
  C : ℝ → ℝ → ℝ
  bottomX : ∀ y, C 0 y=0
  bottomY : ∀ x, C x 0=0
  topX : ∀ y, C 1 y=y
  topY : ∀ x, C x 1=x
  rect : ∀ x y u v, 0≤x → x≤y → y≤1 → 0≤u → u≤v → v≤1 →
    0≤C y v-C x v-C y u+C x u
def printed (θ x y : ℝ) := 1+θ*(1-x)*(1-y)
theorem printed_not_grounded : printed 0 0 0 ≠ 0 := by norm_num [printed]
def fgm (θ x y : ℝ) := x*y*(1+θ*(1-x)*(1-y))
theorem rectangleFactor (θ x y u v : ℝ) :
    fgm θ y v-fgm θ x v-fgm θ y u+fgm θ x u =
      (y-x)*(v-u)*(1+θ*(1-x-y)*(1-u-v)) := by
  unfold fgm; ring
theorem rectanglePositive (θ x y u v : ℝ) (hθ:|θ|≤1)
    (hx:0≤x) (hxy:x≤y) (hy:y≤1) (hu:0≤u) (huv:u≤v) (hv:v≤1) :
    0≤fgm θ y v-fgm θ x v-fgm θ y u+fgm θ x u := by
  rw [rectangleFactor]
  have h1 : |1-x-y|≤1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have h2 : |1-u-v|≤1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have h3 : |θ*(1-x-y)*(1-u-v)|≤1 := by
    rw [abs_mul,abs_mul]
    calc
      |θ| * |1-x-y| * |1-u-v| ≤ 1*1*1 := by
        apply mul_le_mul
        · exact mul_le_mul hθ h1 (abs_nonneg _) (by norm_num)
        · exact h2
        · exact abs_nonneg _
        · norm_num
      _ = 1 := by norm_num
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr huv)) (by
    have h := (abs_le.mp h3).1
    linarith)
def family (θ : ℝ) (hθ:|θ|≤1) : Copula where
  C := fgm θ
  bottomX := by intro y; simp [fgm]
  bottomY := by intro x; simp [fgm]
  topX := by intro y; simp [fgm]
  topY := by intro x; simp [fgm]
  rect x y u v := rectanglePositive θ x y u v hθ
theorem dependenceModel : (family 1 (by norm_num)).C (1/2) (1/2)=5/16 := by
  norm_num [family,fgm]
#print axioms printed_not_grounded
#print axioms rectangleFactor
#print axioms rectanglePositive
#print axioms family
#print axioms dependenceModel
end LeanMathProofs.Corrections.C0021

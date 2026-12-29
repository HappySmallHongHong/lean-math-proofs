import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
/-! Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2020/2020FermatContest.html
Q25. Independent uniforms x,y,z on [0,1]. At fixed x the two permissible
coordinates lie in [0,1] intersect (x−1/2,x+1/2), which has length L(x).
The cross-section is a square of area L(x)²; the probability under the
uniform unit-cube model is the integral of this area. Boundary endpoints
have zero length/area, so strict inequalities yield the same volume. -/
namespace LeanMathProofs.Range0551_0600.N0593
noncomputable def width (x : ℝ) : ℝ := min 1 (x+1/2)-max 0 (x-1/2)
noncomputable def probability : ℝ := ∫ x in (0:ℝ)..1, (width x)^2
theorem slice_left (x : ℝ) (_hx : 0≤x) (h : x≤1/2) : width x=x+1/2 := by
  unfold width
  rw [min_eq_right (by linarith),max_eq_left (by linarith)]
  ring
theorem slice_right (x : ℝ) (h : 1/2≤x) (_hx : x≤1) : width x=3/2-x := by
  unfold width
  rw [min_eq_left (by linarith),max_eq_right (by linarith)]
  ring
theorem section_domain (x y : ℝ) :
    (0≤y ∧ y≤1 ∧ -(1/2)<x-y ∧ x-y<1/2) ↔
    (max 0 (x-1/2)≤y ∧ y≤min 1 (x+1/2) ∧ x-1/2<y ∧ y<x+1/2) := by
  simp only [max_le_iff,le_min_iff]
  constructor
  · rintro ⟨h1,h2,h3,h4⟩
    exact ⟨⟨h1,by linarith⟩,⟨h2,by linarith⟩,by linarith,by linarith⟩
  · rintro ⟨⟨h1,_⟩,⟨h2,_⟩,h3,h4⟩
    exact ⟨h1,h2,by linarith,by linarith⟩

open Set MeasureTheory
def admissible (x : ℝ) : Set ℝ :=
  {y | 0≤y ∧ y≤1 ∧ -(1/2)<x-y ∧ x-y<1/2}
theorem slice_measure (x : ℝ) :
    volume (admissible x)=ENNReal.ofReal (width x) := by
  have hlo : Ioo (max 0 (x-1/2)) (min 1 (x+1/2)) ⊆ admissible x := by
    intro y hy
    simp only [mem_Ioo,max_lt_iff,lt_min_iff] at hy
    obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩:=hy
    exact ⟨h1.le,h3.le,by linarith,by linarith⟩
  have hhi : admissible x ⊆ Icc (max 0 (x-1/2)) (min 1 (x+1/2)) := by
    intro y hy
    exact ⟨((section_domain x y).mp hy).1,((section_domain x y).mp hy).2.1⟩
  have h₁ := measure_mono (μ:=volume) hlo
  have h₂ := measure_mono (μ:=volume) hhi
  rw [Real.volume_Ioo] at h₁
  rw [Real.volume_Icc] at h₂
  exact le_antisymm h₂ h₁
theorem cross_section_measure (x : ℝ) :
    (volume : Measure ℝ).prod volume ((admissible x) ×ˢ (admissible x)) =
      (ENNReal.ofReal (width x))^2 := by
  rw [Measure.prod_prod,slice_measure,pow_two]

theorem integral_left : (∫ x in (0:ℝ)..(1/2), (x+1/2)^2)=7/24 := by
  rw [intervalIntegral.integral_comp_add_right (fun x : ℝ => x^2) (1/2)]
  rw [integral_pow]
  norm_num
theorem integral_right : (∫ x in (1/2:ℝ)..1, (3/2-x)^2)=7/24 := by
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^2) (3/2)]
  rw [integral_pow]
  norm_num
theorem probability_value : probability=7/12 := by
  have hcont : Continuous (fun x : ℝ => (width x)^2) := by
    unfold width
    fun_prop
  have hleft : (∫ x in (0:ℝ)..(1/2), (width x)^2) =
      ∫ x in (0:ℝ)..(1/2), (x+1/2)^2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    change (width x)^2=(x+1/2)^2
    rw [slice_left x hx.1 hx.2]
  have hright : (∫ x in (1/2:ℝ)..1, (width x)^2) =
      ∫ x in (1/2:ℝ)..1, (3/2-x)^2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    change (width x)^2=(3/2-x)^2
    rw [slice_right x hx.1 hx.2]
  unfold probability
  rw [← intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 (1/2))
      (hcont.intervalIntegrable (1/2) 1),hleft,hright,integral_left,integral_right]
  norm_num
#print axioms slice_left
#print axioms slice_right
#print axioms section_domain
#print axioms slice_measure
#print axioms cross_section_measure
#print axioms integral_left
#print axioms integral_right
#print axioms probability_value
end LeanMathProofs.Range0551_0600.N0593

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
/-! Foster–Greer–Thorbecke poverty-gap measure axioms, focus,
normalization, monotonicity, scale invariance, population anonymity,
subgroup decomposition. Two-income positive poverty line scope,
equal weights; source World Bank, Poverty and Inequality Measures,
https://thedocs.worldbank.org/en/doc/188741593198877842-0050022020/render/measuringconsumptioncompulsoryreadingsall.pdf#page=523 .
Single-income score plus two-income aggregate gives equal-size
subgroup decomposition exactly. -/
namespace LeanMathProofs.Range0451_0500.N0492
structure PM where
  one : ℝ→ℝ→ℝ
  two : ℝ→ℝ→ℝ→ℝ
  nonneg : ∀ z x,0<z→0≤x→0≤one z x
  normalization : ∀ z,0<z→ one z 0=1
  strictPoor : ∀ z x y,0<z→0≤x→x<y→y≤z→ one z y<one z x
  focus : ∀ z x,0<z→z≤x→ one z x=0
  mono : ∀ z x y,0<z→0≤x→x≤y→ one z y≤one z x
  scale : ∀ z x a,0<z→0≤x→0<a→ one (a*z) (a*x)=one z x
  decomposition : ∀ z x y,0<z→0≤x→0≤y→two z x y=(one z x+one z y)/2
theorem anonymity (P : PM) (z x y : ℝ) (hz : 0<z) (hx : 0≤x) (hy : 0≤y) :
    P.two z x y=P.two z y x := by rw [P.decomposition z x y hz hx hy,P.decomposition z y x hz hy hx,add_comm]
theorem strictSubgroup (P : PM) (z x y x' : ℝ) (hz : 0<z)
    (hx : 0≤x) (hy : 0≤y) (h : x<x') (hpoor : x'≤z) : P.two z x' y<P.two z x y := by
  rw [P.decomposition z x y hz hx hy,P.decomposition z x' y hz (hx.trans (le_of_lt h)) hy]
  have hh:=P.strictPoor z x x' hz hx h hpoor
  linarith
theorem subgroupMono (P : PM) (z x y x' y' : ℝ) (hz : 0<z)
    (hx : 0≤x) (hy : 0≤y) (h1 : P.one z x≤P.one z x') (h2 : P.one z y≤P.one z y')
    (hx' : 0≤x') (hy' : 0≤y') : P.two z x y≤P.two z x' y' := by
  rw [P.decomposition z x y hz hx hy,P.decomposition z x' y' hz hx' hy']
  linarith
noncomputable def gap (z x : ℝ) := max 0 (1-x/z)
noncomputable def model : PM where
  one := gap
  two := fun z x y=>(gap z x+gap z y)/2
  nonneg := by intro z x hz hx; exact le_max_left _ _
  normalization := by intro z hz; simp [gap]
  strictPoor := by
    intro z x y hz hx hxy hy
    unfold gap
    have h1 : x/z<y/z := (div_lt_div_iff_of_pos_right hz).mpr hxy
    have h2 : y/z≤1 := (div_le_iff₀ hz).mpr (by simpa using hy)
    rw [max_eq_right (by linarith : 0≤1-y/z),max_eq_right (by linarith : 0≤1-x/z)]
    linarith
  focus := by
    intro z x hz h
    unfold gap
    apply max_eq_left
    have hh := (le_div_iff₀ hz).mpr (show 1*z≤x by simpa)
    linarith
  mono := by
    intro z x y hz hx h
    unfold gap; apply max_le_max le_rfl
    have hh := (div_le_div_iff_of_pos_right hz).mpr h
    linarith
  scale := by
    intro z x a hz hx ha
    unfold gap
    have e : a*x/(a*z)=x/z := by field_simp [ne_of_gt hz,ne_of_gt ha]; ring
    rw [e]
  decomposition := by intros; rfl
#print axioms anonymity
#print axioms strictSubgroup
#print axioms subgroupMono
#print axioms model
end LeanMathProofs.Range0451_0500.N0492

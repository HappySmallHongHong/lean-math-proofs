import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
/-! Yaari, The Dual Theory of Choice under Risk, Econometrica55 (1987),
95–115. https://doi.org/10.2307/1911158 . Fixed two quantile cells,
ordered normalized payments in [0,1]; numerical mixture-affine dual
utility representation of payment mixing (not probability mixing).
Certainty normalization, monotonicity, comonotonic affinity. We prove
the exact representation on this cell and the sharp certainty equivalent,
including non-linear-in-probabilities extension not claimed. -/
namespace LeanMathProofs.Range0951_1000.N0982
structure Prospect where
  low : ℝ
  high : ℝ
  low0 : 0≤low
  ordered : low≤high
  high1 : high≤1

@[ext] theorem Prospect.ext' {x y : Prospect} (ha : x.low=y.low) (hb : x.high=y.high) : x=y := by
  cases x; cases y; simp_all

def certain (x : ℝ) (h0 : 0≤x) (h1 : x≤1) : Prospect := ⟨x,x,h0,le_rfl,h1⟩
def step : Prospect := ⟨0,1,by norm_num,by norm_num,by norm_num⟩
def mix (x y : Prospect) (t : ℝ) (ht : 0≤t) (ht' : t≤1) : Prospect where
  low := t*x.low+(1-t)*y.low
  high := t*x.high+(1-t)*y.high
  low0 := add_nonneg (mul_nonneg ht x.low0) (mul_nonneg (sub_nonneg.mpr ht') y.low0)
  ordered := add_le_add (mul_le_mul_of_nonneg_left x.ordered ht) (mul_le_mul_of_nonneg_left y.ordered (sub_nonneg.mpr ht'))
  high1 := by
    nlinarith [mul_le_mul_of_nonneg_left x.high1 ht,mul_le_mul_of_nonneg_left y.high1 (sub_nonneg.mpr ht')]

structure DualUtility where
  u : Prospect→ℝ
  constant : ∀ x h0 h1, u (certain x h0 h1)=x
  mono : ∀ x y, x.low≤y.low→x.high≤y.high→u x≤u y
  affine : ∀ x y t ht ht', u (mix x y t ht ht')=t*u x+(1-t)*u y

theorem weightBounds (D : DualUtility) : 0≤D.u step ∧ D.u step≤1 := by
  have h0 := D.mono (certain 0 (by norm_num) (by norm_num)) step (by norm_num [certain,step]) (by norm_num [certain,step])
  have h1 := D.mono step (certain 1 (by norm_num) (by norm_num)) (by norm_num [certain,step]) (by norm_num [certain,step])
  rw [D.constant] at h0 h1
  exact ⟨h0,h1⟩

theorem representation (D : DualUtility) (x : Prospect) :
    D.u x = x.low+(x.high-x.low)*D.u step := by
  by_cases h : x.high=x.low
  · have hx : x=certain x.low x.low0 (by linarith [x.high1]) := Prospect.ext' rfl h
    rw [hx,D.constant]; simp [certain]
  · have hd : 0<x.high-x.low := sub_pos.mpr (lt_of_le_of_ne x.ordered (Ne.symm h))
    by_cases hh : x.high-x.low=1
    · have hx : x=step := Prospect.ext' (by simp [step]; linarith [x.low0,x.high1]) (by simp [step]; linarith [x.low0,x.high1])
      rw [hx]; simp [step]
    · have hh' : x.high-x.low<1 := lt_of_le_of_ne (by linarith [x.high1,x.low0]) hh
      let t := x.high-x.low
      let k := x.low/(1-t)
      have ht : 0≤t := hd.le
      have ht' : t≤1 := hh'.le
      have hk0 : 0≤k := div_nonneg x.low0 (sub_nonneg.mpr ht')
      have hk1 : k≤1 := (div_le_iff₀ (sub_pos.mpr hh')).2 (by linarith [x.high1])
      have he : (1-t)*k=x.low := by dsimp [k]; field_simp [show 1-t≠0 by exact (sub_pos.mpr hh').ne']
      have hx : x=mix step (certain k hk0 hk1) t ht ht' := Prospect.ext' (by simp [mix,step,certain,he]) (by simp [mix,step,certain,he,t])
      conv_lhs => rw [hx,D.affine,D.constant]
      change t*D.u step+(1-t)*k=x.low+t*D.u step
      rw [he]; ring

def model (w : ℝ) (h0 : 0≤w) (h1 : w≤1) : DualUtility where
  u x := (1-w)*x.low+w*x.high
  constant := by intros; simp [certain]; ring
  mono := by intro x y ha hb; exact add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr h1)) (mul_le_mul_of_nonneg_left hb h0)
  affine := by intros; simp [mix]; ring

theorem equivalent (D : DualUtility) (x : Prospect) :
    x.low≤D.u x ∧ D.u x≤x.high := by
  rw [representation]
  have h := weightBounds D
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr x.ordered) h.1]
  · nlinarith [mul_le_mul_of_nonneg_left h.2 (sub_nonneg.mpr x.ordered)]

theorem concrete : (model (1/4) (by norm_num) (by norm_num)).u step=1/4 := by norm_num [model,step]

#print axioms weightBounds
#print axioms representation
#print axioms model
#print axioms equivalent
#print axioms concrete
end LeanMathProofs.Range0951_1000.N0982

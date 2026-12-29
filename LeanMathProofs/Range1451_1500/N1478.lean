import Mathlib

namespace LeanMathProofs.Range1451_1500.N1478

-- Parametrization: Q lies on segment AP for A=(-5,0), P=(11,p).
def onAP (x y p : ℝ) : Prop := x^2+y^2=25 ∧ 0<y ∧ 0<p ∧ 16*y=(x+5)*p
theorem area_max (x y p : ℝ) (h : onAP x y p) : 5*y≤25 := by
  rcases h with ⟨h1,h2,h3,h4⟩
  by_contra hn
  have hh : 5<y := by linarith
  nlinarith [sq_nonneg x, sq_nonneg (y-5)]
theorem peak_witness : onAP 0 5 16 := by norm_num [onAP]
theorem peak_unique (x y p : ℝ) (h : onAP x y p) : 5*y=25 ↔ x=0 ∧ y=5 ∧ p=16 := by
  rcases h with ⟨h1,h2,h3,h4⟩
  constructor
  · intro he
    have hy : y=5 := by linarith
    rw [hy] at h1 h4
    have hx : x=0 := by nlinarith [sq_nonneg x]
    rw [hx] at h4
    exact ⟨hx,hy,by linarith⟩
  · rintro ⟨rfl,rfl,rfl⟩; norm_num
theorem midpoint_unique (x y p : ℝ) :
    (onAP x y p ∧ x=3 ∧ y=p/2) ↔ x=3 ∧ y=4 ∧ p=8 := by
  constructor
  · rintro ⟨⟨h1,h2,h3,h4⟩,rfl,rfl⟩
    have hp : (p-8)*(p+8)=0 := by nlinarith
    rcases mul_eq_zero.mp hp with hp|hp
    · have : p=8 := by linarith
      exact ⟨rfl,by linarith,by linarith⟩
    · linarith
  · rintro ⟨rfl,rfl,rfl⟩; norm_num [onAP]
theorem area_ratio_unique (x y p : ℝ) :
    (onAP x y p ∧ 5*y=8*p/4) ↔ x=7/5 ∧ y=24/5 ∧ p=12 := by
  constructor
  · rintro ⟨⟨h1,h2,h3,h4⟩,h5⟩
    have hf : (x-7/5)*p=0 := by nlinarith
    have hx : x=7/5 := by
      rcases mul_eq_zero.mp hf with hf|hf <;> linarith
    rw [hx] at h1
    have hy0 : (y-24/5)*(y+24/5)=0 := by nlinarith
    have hy : y=24/5 := by
      rcases mul_eq_zero.mp hy0 with hy0|hy0 <;> linarith
    exact ⟨hx,hy,by linarith⟩
  · rintro ⟨rfl,rfl,rfl⟩; norm_num [onAP]

#print axioms area_max
#print axioms peak_witness
#print axioms peak_unique
#print axioms midpoint_unique
#print axioms area_ratio_unique

end LeanMathProofs.Range1451_1500.N1478

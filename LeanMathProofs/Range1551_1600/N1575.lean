import Mathlib
namespace LeanMathProofs.Range1551_1600.N1575
theorem positiveUnique (a b c d u v : ℝ) (ha : 0<a) (hd : 0<d)
    (hb : 0≤b) (hc : 0≤c) (hu : 0<u) (hv : 0<v) (hD : 0<a*d-b*c) :
    ∃! z : ℝ × ℝ, 0<z.1 ∧ 0<z.2 ∧ a*z.1-b*z.2=u ∧ -c*z.1+d*z.2=v := by
  let x := (d*u+b*v)/(a*d-b*c)
  let y := (c*u+a*v)/(a*d-b*c)
  refine ⟨(x,y), ⟨?_,?_,?_,?_⟩, ?_⟩
  · dsimp [x]; positivity
  · dsimp [y]; positivity
  · dsimp [x,y]; field_simp [hD.ne']; ring
  · dsimp [x,y]; field_simp [hD.ne']; ring
  · rintro ⟨X,Y⟩ ⟨_,_,h1,h2⟩
    dsimp at h1 h2
    apply Prod.ext
    · change X=x
      dsimp [x]; apply (eq_div_iff hD.ne').mpr
      linear_combination d*h1 + b*h2
    · change Y=y
      dsimp [y]; apply (eq_div_iff hD.ne').mpr
      linear_combination c*h1 + a*h2
theorem determinantNecessity (a b c d u v x y : ℝ)
    (hb : 0≤b) (hc : 0≤c) (hu : 0<u) (hv : 0<v)
    (hx : 0<x) (hy : 0<y) (h1 : a*x-b*y=u) (h2 : -c*x+d*y=v) :
    0<a ∧ 0<d ∧ 0<a*d-b*c := by
  have ha : 0<a := by
    by_contra! h; nlinarith [mul_nonpos_of_nonpos_of_nonneg h hx.le, mul_nonneg hb hy.le]
  have hd : 0<d := by
    by_contra! h; nlinarith [mul_nonpos_of_nonpos_of_nonneg h hy.le, mul_nonneg hc hx.le]
  refine ⟨ha,hd,?_⟩
  have hD : (a*d-b*c)*x=d*u+b*v := by linear_combination d*h1 + b*h2
  apply pos_of_mul_pos_left (show 0<(a*d-b*c)*x by rw [hD]; positivity) hx.le
#print axioms positiveUnique
#print axioms determinantNecessity
end LeanMathProofs.Range1551_1600.N1575

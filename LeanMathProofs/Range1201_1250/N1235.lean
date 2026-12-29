import Mathlib.Tactic
namespace LeanMathProofs.Range1201_1250.N1235
/-! CMS COMC 1998 A8. Corner sphere centers at coordinates r or 32-r.
A large sphere touching all these corners has center (x,y,z).
Equal center distances (r+15) imply x=y=z=16 when 0<r<16.
Its contact with (r,r,r) yields r=(16√3-15)/(√3+1). -/
theorem radius (r x y z : ℝ) (hr : 0<r) (hR : r<16)
    (h₁ : (x-r)^2+(y-r)^2+(z-r)^2=(r+15)^2)
    (h₂ : (x-(32-r))^2+(y-r)^2+(z-r)^2=(r+15)^2)
    (h₃ : (x-r)^2+(y-(32-r))^2+(z-r)^2=(r+15)^2)
    (h₄ : (x-r)^2+(y-r)^2+(z-(32-r))^2=(r+15)^2) :
    x=16 ∧ y=16 ∧ z=16 ∧ r=(16*Real.sqrt 3-15)/(Real.sqrt 3+1) := by
  have fact (w : ℝ) (h : (w-r)^2-(w-(32-r))^2=0) : w=16 := by
    have hz : (32-2*r)*(2*w-32)=0 := by nlinarith
    rcases mul_eq_zero.mp hz with hh | hh
    · linarith
    · linarith
  have hx : x=16 := fact x (by linarith [h₁,h₂])
  have hy : y=16 := fact y (by linarith [h₁,h₃])
  have hz : z=16 := fact z (by linarith [h₁,h₄])
  refine ⟨hx,hy,hz,?_⟩
  rw [hx,hy,hz] at h₁
  have hs := Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
  have hn := Real.sqrt_nonneg 3
  have hspos := Real.sqrt_pos.2 (show (0:ℝ)<3 by norm_num)
  have he : (Real.sqrt 3*(16-r))^2=(r+15)^2 := calc
    _ = 3*(16-r)^2 := by rw [mul_pow,hs]
    _ = _ := by linarith [h₁]
  have ha : 0≤Real.sqrt 3*(16-r) := mul_nonneg hn (by linarith)
  have hf : (Real.sqrt 3*(16-r)-(r+15))*(Real.sqrt 3*(16-r)+(r+15))=0 := by nlinarith only [he]
  rcases mul_eq_zero.mp hf with hf | hf
  · apply (eq_div_iff (show Real.sqrt 3+1≠0 by positivity)).2
    nlinarith only [hf]
  · linarith
#print axioms radius
end LeanMathProofs.Range1201_1250.N1235

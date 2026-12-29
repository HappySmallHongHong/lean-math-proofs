import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
/-!
# Euclid 2021 Q5(b)
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2021/2021EuclidContest.html
A=(0,0), B=(w,0), D=(w,2x), E=(0,2x), with x,w>0 and the equilateral
triangle BCD on the exterior right of the rectangle. Its apex C=(w+u,x)
for u>0, equal side squared gives u²+x²=4x². AD parallel BC gives
w*x=2x*u. Then AC²=(w+u)²+x², AD²=w²+4x².
The question asks AB in terms of x, and r,s positive integers with
AC/AD=√(r/s). The answer is w=2√3*x, r=7,s=4.
-/
namespace LeanMathProofs.Range0201_0250.N0244
theorem width_and_ratio (x w u : ℝ) (hx : 0<x) (_hw : 0<w) (hu : 0<u)
    (hequil : u^2+x^2=(2*x)^2) (hparallel : w*x=2*x*u) :
    w=2*Real.sqrt 3*x ∧
      Real.sqrt ((w+u)^2+x^2)/Real.sqrt (w^2+(2*x)^2)=Real.sqrt (7/4) := by
  have hs : (Real.sqrt (3:ℝ))^2=3 := Real.sq_sqrt (by norm_num)
  have hsp : 0<Real.sqrt (3:ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hf : (u-Real.sqrt 3*x)*(u+Real.sqrt 3*x)=0 := by
    nlinarith only [hequil,congrArg (fun q : ℝ => q*x^2) hs]
  have hu' : u=Real.sqrt 3*x := by
    rcases mul_eq_zero.mp hf with hf | hf
    · linarith
    · linarith [mul_pos hsp hx]
  have hww : x*(w-2*u)=0 := by linarith [hparallel]
  have hw' : w=2*u := by linarith [(mul_eq_zero.mp hww).resolve_left (ne_of_gt hx)]
  refine ⟨by rw [hw',hu']; ring,?_⟩
  have hn : (w+u)^2+x^2=28*x^2 := by rw [hw']; nlinarith [hequil]
  have hd : w^2+(2*x)^2=16*x^2 := by rw [hw']; nlinarith [hequil]
  rw [hn,hd]
  have hn0 : 0≤28*x^2 := by positivity
  have hd0 : 0<16*x^2 := by positivity
  have hds : 0<Real.sqrt (16*x^2) := Real.sqrt_pos.2 hd0
  have hsq :
      (Real.sqrt (28*x^2)/Real.sqrt (16*x^2))^2=7/4 := by
    rw [div_pow,Real.sq_sqrt hn0,Real.sq_sqrt hd0.le]
    field_simp [ne_of_gt hx]
    ring
  have hs' : (Real.sqrt (7/4:ℝ))^2=7/4 := Real.sq_sqrt (by norm_num)
  have hfac :
      (Real.sqrt (28*x^2)/Real.sqrt (16*x^2)-Real.sqrt (7/4))*
      (Real.sqrt (28*x^2)/Real.sqrt (16*x^2)+Real.sqrt (7/4))=0 := by
    nlinarith only [hsq,hs']
  rcases mul_eq_zero.mp hfac with h | h
  · linarith
  · have hnn : 0≤Real.sqrt (28*x^2)/Real.sqrt (16*x^2) := by positivity
    have hp : 0<Real.sqrt (7/4:ℝ) := Real.sqrt_pos.2 (by norm_num)
    linarith
#print axioms width_and_ratio
end LeanMathProofs.Range0201_0250.N0244

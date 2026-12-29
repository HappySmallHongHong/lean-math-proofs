import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-!
# CIMC 2019 A6
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2019/2019CIMC.html
Two complementary sectors of a paper circle of radius R form two cones
with the same slant height R. Their base radii r,s satisfy r+s=R.
Lateral area ratio 2:1 cancels πR, giving r=2s. Positive heights h,k
satisfy Pythagoras. The volume ratio cancels π/3 and equals r²h/(s²k).
-/
namespace LeanMathProofs.Range0401_0450.N0403
theorem volume_ratio (R r s h k : ℝ) (_hR : 0<R) (_hr : 0<r) (hs : 0<s)
    (hh : 0<h) (hk : 0<k) (hsum : r+s=R) (hratio : r=2*s)
    (htri : r^2+h^2=R^2) (htri' : s^2+k^2=R^2) :
    r^2*h/(s^2*k)=Real.sqrt 10 := by
  have hR' : R=3*s := by linarith
  rw [hratio,hR'] at htri
  rw [hR'] at htri'
  have hh2 : h^2=5*s^2 := by nlinarith only [htri]
  have hk2 : k^2=8*s^2 := by nlinarith only [htri']
  have hden : 0<s^2*k := by positivity
  have heq : (r^2*h/(s^2*k))^2=10 := by
    rw [hratio,div_pow]
    have hnum : (((2*s)^2*h)^2)=(2*s)^4*h^2 := by ring
    have hden' : (s^2*k)^2=s^4*k^2 := by ring
    rw [hnum,hden',hh2,hk2]
    field_simp [ne_of_gt hs]
    ring
  have hs10 : (Real.sqrt (10:ℝ))^2=10 := Real.sq_sqrt (by norm_num)
  have hpos : 0<r^2*h/(s^2*k) := by positivity
  have hp : 0<Real.sqrt (10:ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hf : (r^2*h/(s^2*k)-Real.sqrt 10)*(r^2*h/(s^2*k)+Real.sqrt 10)=0 := by
    nlinarith only [heq,hs10]
  rcases mul_eq_zero.mp hf with h | h <;> linarith
#print axioms volume_ratio
end LeanMathProofs.Range0401_0450.N0403

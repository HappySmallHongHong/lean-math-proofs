import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-! Bătinetu-Giurgiu, Sitaru, Anastase, Ji Chen's inequality revisited form,
Romanian Mathematical Magazine (2022), equation (5).
https://www.ssmrmh.ro/wp-content/uploads/2022/04/JI-CHENS-INEQUALITY-REVISITED-FORM.pdf#page=1
-/
namespace LeanMathProofs.Range0101_0150.N0146
private theorem alt_bound (a b c : ℝ) :
    3/4*(a+b+c)^2 ≤ (a^2+1)*(b^2+1)*(c^2+1) := by
  have h : 4*(a^2+1)*(b^2+1)*(c^2+1)-3*(a+b+c)^2 =
      (c^2+1)*((2*a*b-1)^2+(a-b)^2)+3*((a+b)*c-1)^2 := by ring
  have hn : 0≤(c^2+1)*((2*a*b-1)^2+(a-b)^2)+3*((a+b)*c-1)^2 := by positivity
  linarith

theorem solution (m n p x y z : ℝ) (hm : 0<m) (hn : 0<n) (hp : 0<p)
    (_hx : 0<x) (_hy : 0<y) (_hz : 0<z) :
    3/4*(m*n*x*y+n*p*y*z+p*m*z*x)^2 ≤ (x^2*y^2+p^2)*(y^2*z^2+m^2)*(z^2*x^2+n^2) := by
  have h := alt_bound (x*y/p) (y*z/m) (z*x/n)
  have hF : 0≤(m*n*p)^2 := by positivity
  have hg := mul_le_mul_of_nonneg_left h hF
  have hL : (m*n*p)^2*(3/4*(x*y/p+y*z/m+z*x/n)^2)=
      3/4*(m*n*x*y+n*p*y*z+p*m*z*x)^2 := by
    field_simp [hm.ne',hn.ne',hp.ne']
    ring
  have hR : (m*n*p)^2*(( (x*y/p)^2+1)*((y*z/m)^2+1)*((z*x/n)^2+1))=
      (x^2*y^2+p^2)*(y^2*z^2+m^2)*(z^2*x^2+n^2) := by
    field_simp [hm.ne',hn.ne',hp.ne']
    ring
  rwa [hL,hR] at hg
#print axioms solution
end LeanMathProofs.Range0101_0150.N0146

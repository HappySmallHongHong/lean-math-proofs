import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-! Shi and Wu (2012), Lemma 1, inequality (3.2), p.23.
https://epa.oszk.hu/05400/05408/00029/pdf/EPA05408_AMAPN_2012_1_21-24.pdf#page=1
-/
namespace LeanMathProofs.Range0101_0150.N0132
noncomputable section
def P (x y z : ℝ) : ℝ :=
  x^7+y^7+z^7-((y+z)*x^6+(z+x)*y^6+(x+y)*z^6)-
  ((y^2+z^2)*x^5+(z^2+x^2)*y^5+(x^2+y^2)*z^5)+
  ((y^3+z^3)*x^4+(z^3+x^3)*y^4+(x^3+y^3)*z^4)+
  (y*z*(y+z)*x^4+z*x*(z+x)*y^4+x*y*(x+y)*z^4)+
  x*y*z*(x^4+y^4+z^4)-x*y*z*(y^2*z^2+z^2*x^2+x^2*y^2)-
  x^2*y^2*z^2*(x+y+z)

private theorem sorted (x y z : ℝ) (hx : 0≤x) (hxy : x≤y) (hyz : y≤z) :
    0≤P x y z := by
  let a := y-x
  let b := z-y
  have ha : 0≤a := sub_nonneg.mpr hxy
  have hb : 0≤b := sub_nonneg.mpr hyz
  have h : P x y z =
    4*(b^2+a*b+a^2)^2*x^3+
    2*(2*a+b)*(b^2+a*b+a^2)*(4*b^2+a*b+a^2)*x^2+
    (19*b^2*a^4+39*b^4*a^2+5*b^6+23*b^5*a+33*a^3*b^3+3*b*a^5+a^6)*x+
    b^2*(2*a+b)*(b^4+4*a*b^3+6*a^2*b^2+4*a^3*b+2*a^4) := by
    unfold P a b
    ring
  rw [h]
  positivity

theorem solution (x y z : ℝ) (hx : 0≤x) (hy : 0≤y) (hz : 0≤z) :
    0≤P x y z := by
  by_cases hxy : x≤y
  · by_cases hyz : y≤z
    · exact sorted x y z hx hxy hyz
    · have hzy : z≤y := le_of_lt (lt_of_not_ge hyz)
      by_cases hxz : x≤z
      · have h := sorted x z y hx hxz hzy
        have h' : P x y z = P x z y := by unfold P; ring
        rwa [h']
      · have h := sorted z x y hz (le_of_lt (lt_of_not_ge hxz)) hxy
        have h' : P x y z = P z x y := by unfold P; ring
        rwa [h']
  · have hyx : y≤x := le_of_lt (lt_of_not_ge hxy)
    by_cases hxz : x≤z
    · have h := sorted y x z hy hyx hxz
      have h' : P x y z = P y x z := by unfold P; ring
      rwa [h']
    · have hzx : z≤x := le_of_lt (lt_of_not_ge hxz)
      by_cases hyz : y≤z
      · have h := sorted y z x hy hyz hzx
        have h' : P x y z = P y z x := by unfold P; ring
        rwa [h']
      · have h := sorted z y x hz (le_of_lt (lt_of_not_ge hyz)) hyx
        have h' : P x y z = P z y x := by unfold P; ring
        rwa [h']
#print axioms solution
end
end LeanMathProofs.Range0101_0150.N0132

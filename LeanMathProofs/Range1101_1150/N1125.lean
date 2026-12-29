import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-! CEMC Galois 2005 Q4(b). Cylinder height H and cone height h
with common radius r and cone slant s. Their stated volume/surface
identities, plus the cone Pythagorean identity, imply h/H = √7. -/
namespace LeanMathProofs.Range1101_1150.N1125

theorem height_relation (r H h s : ℝ) (hr : 0<r) (hH : 0<H) (hh : 0<h)
    (hv : Real.pi*r^2*H=4/3*Real.pi*r^3)
    (ha : Real.pi*r^2+Real.pi*r*s=2*Real.pi*r^2+2*Real.pi*r*H)
    (hp : s^2=h^2+r^2) :
    h/H=Real.sqrt 7 := by
  have hpr : 0<Real.pi*r := mul_pos Real.pi_pos hr
  have hpr2 : 0<Real.pi*r^2 := by positivity
  have hv' : Real.pi*r^2*(H-4*r/3)=0 := by linarith [show Real.pi*r^2*(H-4*r/3)=Real.pi*r^2*H-4/3*Real.pi*r^3 by ring]
  have hrel : H=4*r/3 := sub_eq_zero.mp ((mul_eq_zero.mp hv').resolve_left hpr2.ne')
  have ha' : Real.pi*r*(s-r-2*H)=0 := by linarith [show Real.pi*r*(s-r-2*H)=(Real.pi*r^2+Real.pi*r*s)-(2*Real.pi*r^2+2*Real.pi*r*H) by ring]
  have hs : s=r+2*H := by
    have hz := (mul_eq_zero.mp ha').resolve_left hpr.ne'
    linarith
  have hsq : h^2=7*H^2 := by rw [hs,hrel] at hp; rw [hrel]; nlinarith
  have hsqrt : (Real.sqrt 7)^2=7 := Real.sq_sqrt (by norm_num)
  have heq : (h/H)^2=7 := by rw [div_pow, hsq]; field_simp
  have hf : (h/H-Real.sqrt 7)*(h/H+Real.sqrt 7)=0 := by nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_right (by positivity))

/-- Elementary prime-divisibility descent: no positive integer
denominator makes its square times7 into a square. -/
theorem no_square_seven (m : ℕ) :
    ∀ n : ℕ, 0<m → n^2≠7*m^2 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro n hm he
    have prime7 : Nat.Prime 7 := by norm_num
    have hn7 : 7∣n := prime7.dvd_of_dvd_pow ⟨m^2,he⟩
    obtain ⟨n',hn⟩ := hn7
    rw [hn] at he
    have hh : m^2=7*n'^2 := by nlinarith
    have hm7 : 7∣m := prime7.dvd_of_dvd_pow ⟨n'^2,hh⟩
    obtain ⟨m',hm'⟩ := hm7
    rw [hm'] at hh
    have he' : n'^2=7*m'^2 := by nlinarith
    exact ih m' (by omega) n' (by omega) he'

theorem integer_heights_impossible (r H h s : ℝ) (hr : 0<r) (hH : 0<H) (hh : 0<h)
    (hv : Real.pi*r^2*H=4/3*Real.pi*r^3)
    (ha : Real.pi*r^2+Real.pi*r*s=2*Real.pi*r^2+2*Real.pi*r*H)
    (hp : s^2=h^2+r^2) :
    ¬ ∃ m n : ℕ, H=m ∧ h=n := by
  rintro ⟨m,n,hm,hn⟩
  have hrel := height_relation r H h s hr hH hh hv ha hp
  have hh' := (div_eq_iff (ne_of_gt hH)).mp hrel
  have hsqrt : (Real.sqrt 7)^2=7 := Real.sq_sqrt (by norm_num)
  have he : h^2=7*H^2 := by rw [hh',mul_pow,hsqrt]
  rw [hm,hn] at he
  have he' : n^2=7*m^2 := by exact_mod_cast he
  have hmpos : 0<m := by rw [hm] at hH; exact_mod_cast hH
  exact no_square_seven m n hmpos he'

#print axioms height_relation
#print axioms no_square_seven
#print axioms integer_heights_impossible
end LeanMathProofs.Range1101_1150.N1125

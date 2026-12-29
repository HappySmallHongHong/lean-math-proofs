import Mathlib.Tactic

namespace LeanMathProofs.Range0451_0500.N0459

theorem cryptarithm (d e a r : ℤ)
    (_hd : 0<d ∧ d<10) (_he : 0≤e ∧ e<10)
    (_ha : 0≤a ∧ a<10) (_hr : 0<r ∧ r<10) (hne : d≠r) :
    (1000*d+100*e+10*a+d)*(1000*r+100*e+10*a+r) <
      (1000*r+100*e+10*a+d)*(1000*d+100*e+10*a+r) := by
  have h : 0 < (d-r)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  nlinarith

#print axioms cryptarithm
end LeanMathProofs.Range0451_0500.N0459

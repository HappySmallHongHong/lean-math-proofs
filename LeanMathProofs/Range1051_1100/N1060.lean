import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! CEMC Fryer 2007 Q4(c). Coordinates O=(0,0,0), H=(0,0,z),
C=(0,-c,0), D=(d,0,0); c,d,z positive. Point P divides CD at t,
with squared HP=z²+c²(1-t)²+d²t². -/
namespace LeanMathProofs.Range1051_1100.N1060

noncomputable def ropeSquared (c d z t : ℝ) : ℝ := z^2+c^2*(1-t)^2+d^2*t^2

theorem complete_square (c d z t : ℝ)
    (hc : c^2+z^2=150^2) (hd : d^2+z^2=130^2) (hcd : c^2+d^2=140^2) :
    ropeSquared c d z t = 14400 + 19600*(t-9/14)^2 := by
  have hz : z^2=9900 := by linarith
  have hc' : c^2=12600 := by linarith
  have hd' : d^2=7000 := by linarith
  rw [ropeSquared, hz, hc', hd']
  ring

theorem greatest_saving (c d z : ℝ)
    (hc : c^2+z^2=150^2) (hd : d^2+z^2=130^2) (hcd : c^2+d^2=140^2) :
    (∀ t len : ℝ, 0≤t → t≤1 → 0≤len →
      len^2=ropeSquared c d z t → 150+130-len≤160) ∧
      ∃ t : ℝ, 0≤t ∧ t≤1 ∧ (120:ℝ)^2=ropeSquared c d z t := by
  constructor
  · intro t len _ _ hl hlen
    rw [complete_square c d z t hc hd hcd] at hlen
    have hmin : (120:ℝ) ≤ len := by nlinarith [sq_nonneg (t-9/14)]
    linarith
  · refine ⟨9/14,by norm_num,by norm_num,?_⟩
    rw [complete_square c d z (9/14) hc hd hcd]
    norm_num

#print axioms complete_square
#print axioms greatest_saving
end LeanMathProofs.Range1051_1100.N1060

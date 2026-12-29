import Mathlib

namespace LeanMathProofs.Range1651_1700.N1683
noncomputable section
/-- Local variance model prescribed by Eq. (11), conditional on its scalar variance premises. -/
structure Model where
  a : ℝ
  b : ℝ
  ha : 0 < a
  hb : 0 < b

def exampleModel : Model := ⟨1, 3, by norm_num, by norm_num⟩
def variance (m : Model) (l : ℝ) : ℝ := m.a*l^2 + m.b*(1-l)^2
def minimizer (m : Model) : ℝ := m.b/(m.a+m.b)

theorem minimizer_interior (m : Model) : 0 < minimizer m ∧ minimizer m < 1 := by
  unfold minimizer
  exact ⟨div_pos m.hb (by linarith [m.ha,m.hb]), (div_lt_one (by linarith [m.ha,m.hb])).mpr (by linarith [m.ha])⟩

theorem complete_square (m : Model) (l : ℝ) :
    variance m l = (m.a+m.b)*(l-minimizer m)^2 + m.a*m.b/(m.a+m.b) := by
  unfold variance minimizer
  have hd : m.a+m.b ≠ 0 := ne_of_gt (by linarith [m.ha,m.hb])
  field_simp [hd]
  ring

theorem unique_minimum (m : Model) (l : ℝ) :
    variance m (minimizer m) ≤ variance m l ∧
    (variance m (minimizer m) = variance m l ↔ l=minimizer m) := by
  rw [complete_square m (minimizer m), complete_square m l]
  have hsum : 0 < m.a+m.b := by linarith [m.ha,m.hb]
  simp only [sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add]
  constructor
  · linarith [mul_nonneg hsum.le (sq_nonneg (l-minimizer m))]
  · constructor
    · intro h
      have H : (m.a+m.b)*(l-minimizer m)^2=0 := by linarith
      rcases mul_eq_zero.mp H with H|H
      · linarith
      · have H' := pow_eq_zero H
        linarith
    · intro h
      rw [h]
      ring

#print axioms minimizer_interior
#print axioms complete_square
#print axioms unique_minimum
end
end LeanMathProofs.Range1651_1700.N1683

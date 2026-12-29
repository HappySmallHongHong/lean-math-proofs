import Mathlib.Tactic

namespace LeanMathProofs.Range1251_1300.N1292
-- Bradford, Integers 25 (2025), A54, Proposition 2 (p.2).
-- Exact rational formula consequence: this does not claim the source's
-- extra integrality/divisibility assertions or its open global conjecture.
def y (p x d : ℚ) := p*(x+d)/(4*x-p)
def z (p x d : ℚ) := p*(x+x^2/d)/(4*x-p)
theorem solution (p x d : ℚ) (hp : 0<p) (hx : p/4<x)
    (hx2 : x≤p/2) (hd : 0<d) (hd2 : d≤x) :
    0 < x ∧ x≤y p x d ∧ y p x d≤z p x d ∧
    4/p = 1/x+1/y p x d+1/z p x d := by
  have hx0 : 0<x := by linarith
  have hm : 0<4*x-p := by linarith
  have hxd : 0 < x+x^2/d := by positivity
  have hy : 0<y p x d := by unfold y; positivity
  have hz : 0<z p x d := by unfold z; positivity
  refine ⟨hx0, ?_, ?_, ?_⟩
  · unfold y
    apply (le_div_iff₀ hm).2
    nlinarith [mul_nonneg (show 0 ≤ x by positivity) (show 0 ≤ p-2*x by linarith), mul_pos hp hd]
  · unfold y z
    apply (div_le_div_iff_of_pos_right hm).2
    apply mul_le_mul_of_nonneg_left _ hp.le
    have hh : d ≤ x^2/d := (le_div_iff₀ hd).2 (by nlinarith [mul_nonneg (sub_nonneg.mpr hd2) (show 0≤x+d by positivity)])
    linarith
  · unfold y z
    have hxs : x+d ≠ 0 := by positivity
    have hxsd : x+x^2/d ≠ 0 := hxd.ne'
    field_simp [hp.ne', hx0.ne', hm.ne', hd.ne', hxs, hxsd]
    ; ring
#print axioms solution
end LeanMathProofs.Range1251_1300.N1292

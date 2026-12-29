import Mathlib.Tactic
/-! Andy Liu, Heaven and Earth, Mathematics Competitions 25(2) (2012),
Earthly P25 solution p24: the word minima must be maxima. The final
maximum 23/12 is correct. -/
namespace LeanMathProofs.Corrections.C0030
def gain (x d : ℚ) : ℚ := 1/x-1/(x+d)
theorem formula (x d : ℚ) (hx : 0<x) (hd : 0<d) :
    gain x d=d/(x*(x+d)) := by
  have hxd : x+d≠0 := by positivity
  unfold gain
  field_simp
theorem antitone (x y d : ℚ) (hx : 0<x) (hxy : x≤y) (hd : 0<d) :
    gain y d≤gain x d := by
  have hy : 0<y := lt_of_lt_of_le hx hxy
  rw [formula y d hy hd,formula x d hx hd]
  apply (div_le_div_iff₀ (by positivity : 0<y*(y+d)) (by positivity : 0<x*(x+d))).mpr
  have hden : x*(x+d)≤y*(y+d) := mul_le_mul hxy (add_le_add_right hxy d) (by positivity) (le_of_lt hy)
  exact mul_le_mul_of_nonneg_left hden (le_of_lt hd)
theorem maximum (x y z : ℚ) (hx : 1≤x) (hy : 1≤y) (hz : 1≤z) :
  gain x 1+gain y 2+gain z 3≤23/12 := by
  have h1:=antitone 1 x 1 (by norm_num) hx (by norm_num)
  have h2:=antitone 1 y 2 (by norm_num) hy (by norm_num)
  have h3:=antitone 1 z 3 (by norm_num) hz (by norm_num)
  norm_num [gain] at *
  linarith
theorem attained : gain 1 1+gain 1 2+gain 1 3=23/12 := by norm_num [gain]
theorem not_minimum : gain 2 1+gain 2 2+gain 2 3<gain 1 1+gain 1 2+gain 1 3 := by norm_num [gain]
#print axioms formula
#print axioms antitone
#print axioms maximum
#print axioms attained
#print axioms not_minimum
end LeanMathProofs.Corrections.C0030

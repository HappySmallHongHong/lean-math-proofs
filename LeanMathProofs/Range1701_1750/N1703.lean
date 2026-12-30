import Mathlib
namespace LeanMathProofs.Range1701_1750.N1703

/- Aranda–Ordaz symmetric positive-parameter link, Canterle and Bayer
(2017), Section 5. Exact formula, bounds, complement, and inverse. -/
noncomputable def link (l p : ℝ) : ℝ :=
  2 * (p^l-(1-p)^l) / (l*(p^l+(1-p)^l))
noncomputable def inverse (l η : ℝ) : ℝ :=
  (1+l*η/2)^(1/l) / ((1-l*η/2)^(1/l)+(1+l*η/2)^(1/l))

theorem complement (l p : ℝ) : link l (1-p) = -link l p := by
  unfold link
  rw [show 1-(1-p)=p by ring,add_comm ((1-p)^l)]
  ring

theorem strict_range (l p : ℝ) (hl : 0<l) (hp : 0<p) (hp' : p<1) :
    -2/l < link l p ∧ link l p < 2/l := by
  have ha : 0<p^l := Real.rpow_pos_of_pos hp _
  have hb : 0<(1-p)^l := Real.rpow_pos_of_pos (sub_pos.mpr hp') _
  have hd : 0<l*(p^l+(1-p)^l) := mul_pos hl (add_pos ha hb)
  unfold link
  constructor
  · apply (lt_div_iff₀ hd).mpr
    have he : -2/l*(l*(p^l+(1-p)^l)) = -2*(p^l+(1-p)^l) := by
      field_simp [ne_of_gt hl]
      ring
    rw [he]
    linarith
  · apply (div_lt_iff₀ hd).mpr
    have he : 2/l*(l*(p^l+(1-p)^l)) = 2*(p^l+(1-p)^l) := by
      field_simp [ne_of_gt hl]
      ring
    rw [he]
    linarith

theorem linear_branch (p : ℝ) : link 1 p = 4*p-2 := by
  unfold link
  simp only [Real.rpow_one,one_mul]
  rw [show p+(1-p)=1 by ring,div_one]
  ring

theorem inverse_link (l η : ℝ) (hl : 0<l)
    (hlo : -2<l*η) (hhi : l*η<2) :
    0 < inverse l η ∧ inverse l η < 1 ∧ link l (inverse l η)=η := by
  let a := (1+l*η/2)^(1/l)
  let b := (1-l*η/2)^(1/l)
  have ha0 : 0<1+l*η/2 := by linarith
  have hb0 : 0<1-l*η/2 := by linarith
  have ha : 0<a := Real.rpow_pos_of_pos ha0 _
  have hb : 0<b := Real.rpow_pos_of_pos hb0 _
  have hab : 0<b+a := add_pos hb ha
  have ha' : a^l=1+l*η/2 := by
    dsimp [a]
    rw [← Real.rpow_mul ha0.le,one_div_mul_cancel (ne_of_gt hl),Real.rpow_one]
  have hb' : b^l=1-l*η/2 := by
    dsimp [b]
    rw [← Real.rpow_mul hb0.le,one_div_mul_cancel (ne_of_gt hl),Real.rpow_one]
  have hi : inverse l η=a/(b+a) := rfl
  have hic : 1-inverse l η=b/(b+a) := by
    rw [hi]
    field_simp [ne_of_gt hab]
  refine ⟨?_,?_,?_⟩
  · rw [hi]; exact div_pos ha hab
  · rw [hi]; exact (div_lt_one hab).mpr (by linarith)
  · unfold link
    rw [hic,hi,Real.div_rpow ha.le hab.le,Real.div_rpow hb.le hab.le,ha',hb']
    have hpos : 0<(b+a)^l := Real.rpow_pos_of_pos hab _
    field_simp [ne_of_gt hl,ne_of_gt hpos]
    ring

theorem nonzero_witness : link 1 (3/4) = 1 := by
  rw [linear_branch]
  norm_num

#print axioms nonzero_witness
#print axioms complement
#print axioms strict_range
#print axioms linear_branch
#print axioms inverse_link
end LeanMathProofs.Range1701_1750.N1703

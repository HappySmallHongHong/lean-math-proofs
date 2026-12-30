import Mathlib
/- HodgesAjneHalfCircleGrid — Philipp Berens, circ_otest.m lines50–60, 67–69.
Actual weighted four abstract angular bins at pi/4,3pi/4,5pi/4,7pi/4; origin grid step pi/2. Open-half test and complement have no boundary ties. Derive exact min over adjacent bin sums and quarter rotation, a sharp half-mass bound and equality criterion. Two n=8 nonboundary examples with small exact algebraic output (not asserted calibrated p-values for these binned samples).
https://raw.githubusercontent.com/circstat/circstat-matlab/master/circ_otest.m -/
namespace LeanMathProofs.Range2001_2050.N2014
def gridHalf (a b c d j : ℕ) : ℕ :=
  (if j < 1 ∧ 1 < j+4 then a else 0) +
  (if j < 3 ∧ 3 < j+4 then b else 0) +
  (if j < 5 ∧ 5 < j+4 then c else 0) +
  (if j < 7 ∧ 7 < j+4 then d else 0)
def pairMin (a b c d : ℕ) : ℕ :=
  min (min (a+b) (c+d)) (min (b+c) (d+a))
def gridMinimum (a b c d : ℕ) : ℕ :=
  let n := a+b+c+d
  let h0 := gridHalf a b c d 0
  let h2 := gridHalf a b c d 2
  let h4 := gridHalf a b c d 4
  min (min h0 (n-h0)) (min (min h2 (n-h2)) (min h4 (n-h4)))
def smallOutput (n m : ℕ) : ℚ :=
  ((n : ℚ)-2*m) * (Nat.choose n m : ℚ) / 2^(n-1)
theorem actual_grid_counts (a b c d : ℕ) :
    gridHalf a b c d 0=a+b ∧ gridHalf a b c d 2=b+c ∧ gridHalf a b c d 4=c+d ∧
    gridMinimum a b c d=pairMin a b c d := by
  have h0 : a+b+c+d-(a+b)=c+d := by omega
  have h2 : a+b+c+d-(b+c)=d+a := by omega
  have h4 : a+b+c+d-(c+d)=a+b := by omega
  have g0 : gridHalf a b c d 0=a+b := by simp [gridHalf]
  have g2 : gridHalf a b c d 2=b+c := by simp [gridHalf]
  have g4 : gridHalf a b c d 4=c+d := by simp [gridHalf]
  refine ⟨g0,g2,g4,?_⟩
  simp only [gridMinimum,g0,g2,g4,h0,h2,h4,pairMin]
  omega
theorem quarter_rotation (a b c d : ℕ) :
    gridMinimum a b c d=gridMinimum b c d a := by
  rw [(actual_grid_counts a b c d).2.2.2,(actual_grid_counts b c d a).2.2.2]
  simp [pairMin,min_assoc,min_comm,min_left_comm]
theorem sharp_half_mass (a b c d : ℕ) :
    2*gridMinimum a b c d ≤ a+b+c+d ∧
    (2*gridMinimum a b c d=a+b+c+d ↔ a=c ∧ b=d) := by
  rw [(actual_grid_counts a b c d).2.2.2]
  unfold pairMin
  omega
theorem exact_small_examples :
    gridMinimum 5 2 0 1=1 ∧ gridMinimum 4 2 0 2=2 ∧
    smallOutput 8 (gridMinimum 5 2 0 1)=3/8 ∧
    smallOutput 8 (gridMinimum 4 2 0 2)=7/8 := by
  norm_num [gridMinimum,gridHalf,smallOutput,Nat.choose]
#print axioms actual_grid_counts
#print axioms quarter_rotation
#print axioms sharp_half_mass
#print axioms exact_small_examples
end LeanMathProofs.Range2001_2050.N2014

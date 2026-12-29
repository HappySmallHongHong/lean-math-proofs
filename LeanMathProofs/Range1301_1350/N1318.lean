import Mathlib.Tactic

namespace LeanMathProofs.Range1301_1350.N1318
/-! UKMT Hamilton2023 question 4. Parallelogram represented in its affine edge basis. A=(0,0), B=(1,0), D=(0,1); P=(p,1−p) with 0<p<1/2, Q and R on rays with second/first coordinate 1. Ratios of collinear lengths equal scaling-factor ratios.
Primary source: https://ukmt.org.uk/wp-content/uploads/2023/08/Hamilton_2023_Paper.pdf#page=3 -/
theorem ratio (p q r : ℝ) (hp : 0<p) (hp' : p<1/2)
    (hq : q*(1-p)=1) (hr : r*p=1) :
    1<q ∧ q<r ∧ (q-1)/(r-1)=(p/(1-p))^2 := by
  have hpp : 0<1-p := by linarith
  have hq' : q=1/(1-p) := (eq_div_iff (ne_of_gt hpp)).2 hq
  have hr' : r=1/p := (eq_div_iff (ne_of_gt hp)).2 hr
  have hq1 : 1<q := by
    rw [hq']; apply (lt_div_iff₀ hpp).2; linarith
  have hqr : q<r := by rw [hq',hr']; exact (div_lt_div_iff₀ hpp hp).2 (by linarith)
  refine ⟨hq1,hqr,?_⟩
  rw [hq',hr']
  have hn : 1/p-1 ≠ 0 := by
    have : 1<1/p := (lt_div_iff₀ hp).2 (by linarith)
    linarith
  field_simp [ne_of_gt hp,ne_of_gt hpp,hn]
  ring
#print axioms ratio
end LeanMathProofs.Range1301_1350.N1318

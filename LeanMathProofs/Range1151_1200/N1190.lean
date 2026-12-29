import Mathlib.Tactic
namespace LeanMathProofs.Range1151_1200.N1190
/-- Eight disjoint Venn regions corresponding to exact correct-answer patterns:
none; first only; second only; third only; first-second; first-third; second-third; all. -/
def feasible (x y z t : ℕ) : Prop :=
  ∃ n a b c ab ac bc : ℕ,
  n+a+b+c+ab+ac+bc+t=20 ∧ a+ab+ac+t=x ∧ b+ab+bc+t=y ∧ c+ac+bc+t=z
theorem lower_bound {x y z t : ℕ} (h : feasible x y z t) : x+y+z-40≤t := by
  obtain ⟨n,a,b,c,ab,ac,bc,h1,h2,h3,h4⟩ := h
  omega
theorem attained (x y z : ℕ) (hx : x≤20) (hy : y≤x) (hz : z≤y)
    (hs : 40≤x+y+z) : feasible x y z (x+y+z-40) := by
  refine ⟨0,0,0,0,20-z,20-y,20-x,?_⟩
  omega
theorem solution (x y z : ℕ) (hx : x≤20) (hy : y≤x) (hz : z≤y)
    (hs : 40≤x+y+z) :
    feasible x y z (x+y+z-40) ∧ ∀ t, feasible x y z t → x+y+z-40≤t :=
  ⟨attained x y z hx hy hz hs, fun _ => lower_bound⟩
#print axioms solution
end LeanMathProofs.Range1151_1200.N1190

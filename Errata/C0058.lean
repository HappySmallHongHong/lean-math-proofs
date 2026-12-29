import Mathlib.Tactic
namespace LeanMathProofs.Corrections.C0058
/- Official Maclaurin Olympiad 2023 solution Q4, p.5: final discarded table row
   m=n=15 implies r=y=0 and b=30, not b=0. This does not affect positive solutions. -/
theorem dropped_row (m n r y b : ℤ) (hm : m=15) (hn : n=15)
    (hr : 2*r=m+n-30) (hy : 2*y=m-n) (hb : b=r+30) :
    r=0 ∧ y=0 ∧ b=30 := by omega
theorem printed_row_inconsistent : ¬ ((0:ℤ)=0+30) := by norm_num
theorem corrected_row_excluded : ¬ (0<(0:ℤ) ∧ 0<(0:ℤ) ∧ 0<(30:ℤ)) := by norm_num
#print axioms dropped_row
#print axioms printed_row_inconsistent
#print axioms corrected_row_excluded
end LeanMathProofs.Corrections.C0058

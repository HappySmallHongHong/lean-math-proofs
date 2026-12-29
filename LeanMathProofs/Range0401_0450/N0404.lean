import Mathlib.Data.Finset.Card
import Mathlib.Tactic.IntervalCases
/-!
# CIMC 2019 B2(d)
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2019/2019CIMC.html
The 2×2 grid (a b; c d) has nonzero digits 1,...,9. Its sum
of row and column two-digit numbers is (10a+b)+(10c+d)+
(10a+c)+(10b+d). The source asks for all grids where this sum is 104.
The iff below lists precisely the six grids and proves exhaustiveness.
-/
namespace LeanMathProofs.Range0401_0450.N0404
def Grid (a b c d : ℕ) : Prop :=
  1≤a ∧ a≤9 ∧ 1≤b ∧ b≤9 ∧ 1≤c ∧ c≤9 ∧ 1≤d ∧ d≤9 ∧
  (10*a+b)+(10*c+d)+(10*a+c)+(10*b+d)=104
set_option maxHeartbeats 0 in
theorem grids_iff (a b c d : ℕ) :
    Grid a b c d ↔
    (a,b,c,d)=(1,1,5,9) ∨ (a,b,c,d)=(1,2,4,9) ∨
    (a,b,c,d)=(1,3,3,9) ∨ (a,b,c,d)=(1,4,2,9) ∨
    (a,b,c,d)=(1,5,1,9) ∨ (a,b,c,d)=(4,1,1,1) := by
  constructor
  · rintro ⟨ha,ha',hb,hb',hc,hc',hd,hd',he⟩
    have he' : 20*a+11*(b+c)+2*d=104 := by omega
    have ha4 : a≤4 := by omega
    interval_cases a
    · have hsum : b+c=6 := by omega
      have hd9 : d=9 := by omega
      have hb5 : b≤5 := by omega
      interval_cases b
      · have hc5 : c=5 := by omega
        rw [hc5,hd9]
        decide
      · have hc4 : c=4 := by omega
        rw [hc4,hd9]
        decide
      · have hc3 : c=3 := by omega
        rw [hc3,hd9]
        decide
      · have hc2 : c=2 := by omega
        rw [hc2,hd9]
        decide
      · have hc1 : c=1 := by omega
        rw [hc1,hd9]
        decide
    · exfalso; omega
    · exfalso; omega
    · have hsum : b+c=2 := by omega
      have hd1 : d=1 := by omega
      have hb1 : b=1 := by omega
      have hc1 : c=1 := by omega
      rw [hb1,hc1,hd1]
      decide
  · rintro (h|h|h|h|h|h) <;>
      simp only [Prod.mk.injEq] at h <;>
      rcases h with ⟨rfl,rfl,rfl,rfl⟩ <;> unfold Grid <;> decide
#print axioms grids_iff
end LeanMathProofs.Range0401_0450.N0404

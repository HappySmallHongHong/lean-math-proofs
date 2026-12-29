import Mathlib.Tactic

namespace LeanMathProofs.Range1301_1350.N1316
/-! UKMT Hamilton2023 question 1. Positive divisor n leaves remainder 43 when dividing 2023. Entire solution set, not just count.
Primary source: https://ukmt.org.uk/wp-content/uploads/2023/08/Hamilton_2023_Paper.pdf#page=3 -/
def choices : Finset ℕ := {44,45,55,60,66,90,99,110,132,165,180,198,220,330,396,495,660,990,1980}
theorem bound (n : ℕ) (_hn : n>0) (h : 2023%n=43) : n≤2023 := by
  by_contra hh
  rw [Nat.mod_eq_of_lt (by omega : 2023<n)] at h
  omega
set_option maxHeartbeats 5000000 in
theorem classify (n : ℕ) (hn : 0<n) : 2023%n=43 ↔ n∈choices := by
  constructor
  · intro h
    have hlt : 43<n := by
      have hh := Nat.mod_lt 2023 hn
      omega
    have hdiv : n*(2023/n)=1980 := by
      have hh := Nat.mod_add_div 2023 n
      omega
    have hk0 : 0<2023/n := Nat.div_pos (bound n hn h) hn
    have hk : 2023/n ≤ 45 := by
      have hle : 44*(2023/n)≤n*(2023/n) := Nat.mul_le_mul_right _ (by omega)
      omega
    generalize hk_eq : 2023/n=k at hdiv hk hk0
    interval_cases k <;> simp [choices] <;> omega
  · intro h
    simp [choices] at h
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst n <;> norm_num
theorem count : choices.card=19 := by decide
#print axioms bound
#print axioms classify
#print axioms count
end LeanMathProofs.Range1301_1350.N1316

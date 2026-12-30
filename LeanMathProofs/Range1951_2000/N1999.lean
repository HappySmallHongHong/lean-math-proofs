import Mathlib
/- PageOrderedRankSums — SciPy page_trend_test Notes, column ranks times predicted ranks and sum
Three-treatment distinct within-block ranks, exact sharp single-block extrema10,14 and reversal sum24, two-block sharp bounds20,28. Statistic only, no p-value.
https://docs.scipy.org/doc/scipy/reference/generated/scipy.stats.page_trend_test.html -/
namespace LeanMathProofs.Range1951_2000.N1999
def row (a b c : Fin 3) : ℕ := (a.val+1)+2*(b.val+1)+3*(c.val+1)
theorem sharp_row : ∀ a b c : Fin 3, a≠b → a≠c → b≠c →
    10≤row a b c ∧ row a b c≤14 := by decide
theorem two_block_bound (a b c d e f : Fin 3) (h1:a≠b) (h2:a≠c) (h3:b≠c)
    (h4:d≠e) (h5:d≠f) (h6:e≠f) :
    20 ≤ row a b c+row d e f ∧ row a b c+row d e f ≤ 28 := by
  rcases sharp_row a b c h1 h2 h3 with ⟨a1,a2⟩
  rcases sharp_row d e f h4 h5 h6 with ⟨b1,b2⟩
  constructor <;> omega
theorem sharp_witness : row 0 1 2=14 ∧ row 2 1 0=10 ∧
    row 0 1 2+row 2 1 0=24 := by decide
theorem reversal : ∀ a b c : Fin 3, a≠b → a≠c → b≠c →
    row a b c+row c b a=24 := by decide
#print axioms sharp_row
#print axioms two_block_bound
#print axioms sharp_witness
#print axioms reversal
end LeanMathProofs.Range1951_2000.N1999

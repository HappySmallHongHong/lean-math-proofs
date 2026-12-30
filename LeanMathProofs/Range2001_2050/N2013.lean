import Mathlib
/- StrictNansonBordaSwitch — pref_voting iterative_methods.py strict_nanson lines1621–1645 strictly below mean Borda score elimination
Abstract five linear ballots, initial Borda winner7, second6, third2 is eliminated below mean5; recomputed two-choice Borda 2 versus3 reverses winner. Pure toy preference orders.
https://raw.githubusercontent.com/voting-tools/pref_voting/main/pref_voting/iterative_methods.py -/
namespace LeanMathProofs.Range2001_2050.N2013
open scoped BigOperators
-- Five abstract linear rankings, lower rank number is better.
def ranks (i:Fin 5) : Fin 3→ℕ := if i.val<2 then ![0,2,1] else ![1,0,2]
def borda (a:Fin 3) : ℕ := ∑ i : Fin 5, (2 - ranks i a)
def pair (a b:Fin 3) := (Finset.univ.filter fun i:Fin 5=>ranks i a<ranks i b).card
theorem all_ballots_strict : ∀ i:Fin 5, Function.Injective (ranks i) := by decide
theorem initial_scores : borda 0=7 ∧ borda 1=6 ∧ borda 2=2 := by decide
theorem first_elimination : borda 2<5 ∧ 5≤borda 0 ∧ 5≤borda 1 ∧
    borda 1<borda 0 := by decide
theorem restricted_borda : pair 0 1=2 ∧ pair 1 0=3 ∧ pair 0 1<pair 1 0 := by decide
theorem mean_after_elimination : ((pair 0 1:ℚ)+pair 1 0)/2=5/2 ∧
    (pair 0 1:ℚ)<5/2 ∧ 5/2<(pair 1 0:ℚ) := by
  rw [restricted_borda.1,restricted_borda.2.1]
  norm_num
#print axioms all_ballots_strict
#print axioms initial_scores
#print axioms first_elimination
#print axioms restricted_borda
#print axioms mean_after_elimination
end LeanMathProofs.Range2001_2050.N2013

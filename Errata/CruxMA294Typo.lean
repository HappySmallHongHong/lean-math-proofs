import Mathlib.Tactic.NormNum
namespace CruxMA294Typo
-- The source's equation (a+2)(x-1)=143, specialized at a=9.
theorem corrected_x (x : ℤ) (h : (9+2)*(x-1)=143) : x=14 ∧ x+3=17 := by omega
theorem counterexample : ¬ ((9+2:ℤ)*(13-1)=143) ∧
    (9+2:ℤ)*(14-1)=143 ∧ ¬ (17:ℤ)∣180 := by decide
end CruxMA294Typo
#print axioms CruxMA294Typo.corrected_x
#print axioms CruxMA294Typo.counterexample

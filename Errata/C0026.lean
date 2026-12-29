import Mathlib.Tactic
/-! Andy Liu, Heaven and Earth, Mathematics Competitions 25(2) (2012),
Heavenly P6 solution, p25, repeated 1001 should be 1002 in wrap mapping.
The proof of no repetitions needs period, not just congruence modulo 5. -/
namespace LeanMathProofs.Corrections.C0026
def wrap (i : ℕ) := (i-1)%1000+1
theorem wrap_correction : wrap 1001=1 ∧ wrap 1001≠2 ∧ wrap 1002=2 ∧ wrap 2002=2 := by decide
theorem exact_period (k : ℕ) : (15*k)%1000=0 ↔ k%200=0 := by omega
theorem no_repetitions (k l : ℕ) (hk : k<200) (hl : l<200)
    (he : (15*k)%1000=(15*l)%1000) : k=l := by omega
theorem congruence_alone_not_injective :
    1%5=6%5 ∧ (1:ℕ)≠6 ∧ (15*200)%1000=(15*0)%1000 := by decide
#print axioms wrap_correction
#print axioms exact_period
#print axioms no_repetitions
#print axioms congruence_alone_not_injective
end LeanMathProofs.Corrections.C0026

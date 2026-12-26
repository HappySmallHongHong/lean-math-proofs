import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
/-! Suppes 1972 Finite Equal-Interval Measurement Structures, proof of
Theorem 3, printed p60 (PDF p17), visually checked scanned page.
https://suppescorpus.stanford.edu/sites/g/files/sbiybj32751/files/media/file/finite_equal-interval_measurement_structures_118.pdf#page=17 .
The intermediate printed difference is incorrect; Theorem 3 states
the sum, and the next line is consistent with the sum. This is a local
sign typo, not a counterexample to Theorem 3. -/
namespace Batch09.Errata.SuppesMidpointSign
theorem printedFailure : (3:ℝ)>2 ∧ (2:ℝ)>1 ∧ 2*(2:ℝ)=3+1 ∧ 2*(2:ℝ)≠3-1 := by norm_num
theorem correctRecurrence (a b c : ℝ) (h : 2*b=a+c) : c=2*b-a := by linarith
theorem printedRecurrence (a b c : ℝ) (h : 2*b=a-c) : c=a-2*b := by linarith
#print axioms printedFailure
#print axioms correctRecurrence
#print axioms printedRecurrence
end Batch09.Errata.SuppesMidpointSign

import Mathlib.Tactic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic

set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
/-! HMMT Feb 2025 Guts Q20.
    Primary: https://hmmt-archive.s3.amazonaws.com/tournaments/2025/feb/guts/problems.pdf#page=3
    Official solution: https://hmmt-archive.s3.amazonaws.com/tournaments/2025/feb/guts/solutions.pdf#page=9
    Original mathematical formalization. -/
namespace LeanMathProofs.Range1751_1800.N1772
open BigOperators

def value (i : ℕ) : ℕ := i%3 + 10*(i/3%3) + 100*(i/9%3) + 1000*(i/27%3) + 10000*(i/81%3)+100000*(i/243%3)
def good (i:ℕ) : Bool := decide (0<value i ∧ value i%7=0)
def nbelow (k : ℕ) : ℕ := ((List.range 729).filter fun i => good i && decide (value i<k)).length
theorem digit_encoding (a b c d e f : ℕ) (ha:a<3) (hb:b<3) (hc:c<3) (hd:d<3) (he:e<3) (hf:f<3) :
    ∃ i:ℕ,i<729 ∧ value i=a+10*b+100*c+1000*d+10000*e+100000*f := by
  refine ⟨a+3*b+9*c+27*d+81*e+243*f,by omega,?_⟩
  unfold value; omega
theorem step : ∀ i:Fin 728, value i.val<value (i.val+1) := by decide
theorem increasing (i j:ℕ) (h:i<j) (hj:j<729) : value i<value j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases eq:i=j
    · subst i; exact step ⟨j,by omega⟩
    · exact lt_trans (ih (by omega) (by omega)) (step ⟨j,by omega⟩)
theorem value_inj (i j:ℕ) (hi:i<729) (hj:j<729) (h:value i=value j) : i=j := by
  rcases lt_trichotomy i j with hlt|heq|hgt
  · exact False.elim ((ne_of_lt (increasing i j hlt hj)) h)
  · exact heq
  · exact False.elim ((ne_of_lt (increasing j i hgt hi)) h.symm)
theorem nth_count : nbelow 221221=99 := by decide
theorem target : value 700=221221 ∧ good 700=true := by decide
#print axioms digit_encoding
#print axioms step
#print axioms increasing
#print axioms value_inj
#print axioms nth_count
#print axioms target

end LeanMathProofs.Range1751_1800.N1772

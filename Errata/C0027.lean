import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic
/-!
Andy Liu, Heaven and Earth, Mathematics Competitions 25(2) (2012), Earthly
problem 3, solution pp17–18. In the published p18 (PDF page22) the line calls
the remaining faces coloured, and passes through an incorrect count 158.
The correct number of uncoloured faces is 108, while final paint amount 12g
is correct. This companion is not a counted new source proposition.
-/
namespace LeanMathProofs.Corrections.C0027
/-- Small cubes indexed by three coordinates, faces indexed by direction ± axis. -/
abbrev Face := Fin 3 × Fin 3 × Fin 3 × Fin 6

def outside (t : Face) : Bool :=
  if t.2.2.2.val=0 then t.1.val==0
  else if t.2.2.2.val=1 then t.1.val==2
  else if t.2.2.2.val=2 then t.2.1.val==0
  else if t.2.2.2.val=3 then t.2.1.val==2
  else if t.2.2.2.val=4 then t.2.2.1.val==0
  else t.2.2.1.val==2

theorem original_total : (Finset.univ : Finset Face).card=162 := by decide +kernel
theorem painted_count : (Finset.univ.filter fun t : Face => outside t = true).card=54 := by decide +kernel
theorem unpainted_count : (Finset.univ.filter fun t : Face => outside t = false).card=108 := by decide +kernel
theorem printed_false : (162:ℕ)-54≠158 := by decide
theorem count_correct : (162:ℕ)-54=108 ∧ (108:ℕ)=2*54 := by decide
theorem paint_needed (p : ℚ) (h :
    p*(Finset.univ.filter fun t : Face => outside t=true).card=6) :
    p*(Finset.univ.filter fun t : Face => outside t=false).card=12 := by
  rw [painted_count] at h
  rw [unpainted_count]
  norm_num at h ⊢
  linarith
#print axioms original_total
#print axioms painted_count
#print axioms unpainted_count
#print axioms printed_false
#print axioms count_correct
#print axioms paint_needed
end LeanMathProofs.Corrections.C0027

import Mathlib
/-! Adak–Bakshi–Chandran–Nanoti, INTEGERS26 (2026) A127, Theorem1 Case1 p4. Exact limited scope: General opposite-parity obstruction for arbitrary natural x,y,z,c,k. Explicit red parity opposite to c and blue parity equal to c avoids both red x+y+c=z and blue x+y+k=z. Exactly the infinite case of source theorem; finite same-parity Rado numbers not asserted. -/
namespace LeanMathProofs.Range1951_2000.N1978

theorem red_obstruction (c x y z:ℕ) (hc : c%2=0)
 (hx:x%2=1) (hy:y%2=1) (hz:z%2=1) : x+y+c≠z := by omega
theorem blue_obstruction (k x y z:ℕ) (hk:k%2=1)
 (hx:x%2=0) (hy:y%2=0) (hz:z%2=0) : x+y+k≠z := by omega
theorem reversed_red (c x y z:ℕ) (hc:c%2=1)
 (hx:x%2=0) (hy:y%2=0) (hz:z%2=0) : x+y+c≠z := by omega
theorem reversed_blue (k x y z:ℕ) (hk:k%2=0)
 (hx:x%2=1) (hy:y%2=1) (hz:z%2=1) : x+y+k≠z := by omega
def red (c x:ℕ) : Bool := decide (x%2≠c%2)
theorem no_coloring_solution (c k x y z:ℕ) (h:c%2≠k%2) :
 ¬(red c x=true ∧ red c y=true ∧ red c z=true ∧ x+y+c=z) ∧
 ¬(red c x=false ∧ red c y=false ∧ red c z=false ∧ x+y+k=z) := by
 unfold red;simp only [decide_eq_true_eq,decide_eq_false_iff_not];omega

#print axioms LeanMathProofs.Range1951_2000.N1978.red_obstruction
#print axioms LeanMathProofs.Range1951_2000.N1978.blue_obstruction
#print axioms LeanMathProofs.Range1951_2000.N1978.reversed_red
#print axioms LeanMathProofs.Range1951_2000.N1978.reversed_blue
#print axioms LeanMathProofs.Range1951_2000.N1978.no_coloring_solution
end LeanMathProofs.Range1951_2000.N1978

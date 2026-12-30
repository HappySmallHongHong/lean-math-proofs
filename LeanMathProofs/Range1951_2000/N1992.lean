import Mathlib
/-! Nicolas Jacon, EJC33(4) (2026) P4.34, §2.3 Example4 pp4–5. Exact limited scope: Exact rectangular bead rotation inverse and bounds, 2×3 source block mapping; actual integer bead-membership predicates for source ((3,1),(2,1)), charges(0,0), rotated all integer positions correspond to (empty,(2),(1)), charges(0,−1,1). No general infinite abacus bijection/size theorem. -/
namespace LeanMathProofs.Range1951_2000.N1992

-- Rotate each rectangular bead block, using explicit row/column coordinates.
def rotate (l:ℕ) (i j:ℕ) := (j,l-1-i)
def unrotate (l:ℕ) (r c:ℕ) := (l-1-c,r)
theorem rotation_inverse (l i j:ℕ) (hi:i<l) : unrotate l (rotate l i j).1 (rotate l i j).2=(i,j) := by unfold rotate unrotate;congr 1;omega
theorem inverse_rotation (l r c:ℕ) (hc:c<l) : rotate l (unrotate l r c).1 (unrotate l r c).2=(r,c) := by unfold rotate unrotate;congr 1;omega
theorem block_bounds (l e i j:ℕ) (hi:i<l) (hj:j<e) : (rotate l i j).1<e ∧ (rotate l i j).2<l := by unfold rotate;omega
theorem source_two_by_three : (List.range 2).flatMap (fun i=>(List.range 3).map (rotate 2 i)) = [(0,1),(1,1),(2,1),(0,0),(1,0),(2,0)] := by decide

def oldBead (r p:ℤ) : Prop := if r=0 then p=2 ∨ p= -1 ∨ p≤ -3 else p=1 ∨ p= -1 ∨ p≤ -3
def newBead (r p:ℤ) : Prop := oldBead (1-p%2) (3*(p/2)+r)
theorem source_bead_example (p:ℤ) :
 (newBead 0 p ↔ p≤ -1) ∧ (newBead 1 p ↔ p=0 ∨ p≤ -3) ∧
 (newBead 2 p ↔ p=1 ∨ p≤ -1) := by
 unfold newBead oldBead
 by_cases hp:p%2=0
 · simp [hp];omega
 · have hp1:p%2=1:=by omega
   simp [hp1];omega
#print axioms LeanMathProofs.Range1951_2000.N1992.source_bead_example
#print axioms LeanMathProofs.Range1951_2000.N1992.rotation_inverse
#print axioms LeanMathProofs.Range1951_2000.N1992.inverse_rotation
#print axioms LeanMathProofs.Range1951_2000.N1992.block_bounds
#print axioms LeanMathProofs.Range1951_2000.N1992.source_two_by_three
end LeanMathProofs.Range1951_2000.N1992

import Mathlib
/-! JCMCC130-20, Lemma 2.5 PDF p5: source mixed S5/Y5
degree obstruction after deleting right-centered stars. Conditional
degree bookkeeping for K4,n, not a full graph-decomposition encoding. -/
namespace LeanMathProofs.Range1751_1800.N1793
theorem right_center_obstruction (a b c d : Nat) (h1 : a=b+1) (h2 : c=b) (h3 : b=d+1) :
    ¬ (4∣a ∧ 4∣b ∧ 4∣c ∧ 4∣d) := by omega
theorem left_center_obstruction (a b c d : Nat) (h1 : a=b+1) (h2 : a=c) (h3 : b=d+2) :
    ¬ (4∣a ∧ 4∣b ∧ 4∣c ∧ 4∣d) := by omega
theorem mixed_degree_patterns (n r : Nat) (h : r+3 ≤ n) :
    ¬ (4∣n-r ∧ 4∣n-r-1 ∧ 4∣n-r-2) ∧
    ¬ (4∣n-r ∧ 4∣n-r-1 ∧ 4∣n-r-3) := by omega
def full : Nat := 4095
def rightStars : List Nat := [585,1170,2340]
def degLeft (m v : Nat) := ((List.range 3).filter fun j => m.testBit (3*v+j)).length
def degRight (m v : Nat) := ((List.range 4).filter fun j => m.testBit (3*j+v)).length
def yShape (m : Nat) : Bool := let ds := (List.range 4).map (degLeft m) ++ (List.range 3).map (degRight m); (ds.filter (· == 3)).length == 1 && (ds.filter (· == 2)).length == 1
theorem K43_obstruction : rightStars.all (fun a => rightStars.all fun b => if a != b then !yShape (full ^^^ a ^^^ b) else true)=true := by decide
#print axioms LeanMathProofs.Range1751_1800.N1793.right_center_obstruction
#print axioms LeanMathProofs.Range1751_1800.N1793.left_center_obstruction
#print axioms LeanMathProofs.Range1751_1800.N1793.mixed_degree_patterns
#print axioms LeanMathProofs.Range1751_1800.N1793.K43_obstruction
end LeanMathProofs.Range1751_1800.N1793

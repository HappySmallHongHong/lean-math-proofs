import Mathlib
/-! Otmani–Belbachir, INTEGERS26 (2026) A136, Theorem1 p3 and recurrence p2. Exact limited scope: Exact fourth-order Franel binomial sum and source alternate MacMahon–Strehl sum equality for n0..12; both n4=1810 and source recurrence for n1..10. No unrestricted all-n identity. -/
namespace LeanMathProofs.Range1951_2000.N1982

def F (n:ℕ) := ((List.range (n+1)).map fun k => (Nat.choose n k)^4).sum
def G (n:ℕ) := ((List.range (n+1)).map fun k => (Nat.choose n k)^2*Nat.choose (2*k) n*Nat.choose (2*n-k) n).sum
theorem macmahon_strehl_prefix : (List.range 13).all (fun n=>F n=G n)=true := by decide
theorem nontrivial_value : F 4=1810 ∧ G 4=1810 := by decide
theorem recurrence_prefix : (List.range 10).all (fun i=>
 let n:=i+1
 (n+1)^3*F (n+1)=2*(2*n+1)*(3*n^2+3*n+1)*F n+4*n*(4*n-1)*(4*n+1)*F (n-1))=true := by decide

#print axioms LeanMathProofs.Range1951_2000.N1982.macmahon_strehl_prefix
#print axioms LeanMathProofs.Range1951_2000.N1982.nontrivial_value
#print axioms LeanMathProofs.Range1951_2000.N1982.recurrence_prefix
end LeanMathProofs.Range1951_2000.N1982

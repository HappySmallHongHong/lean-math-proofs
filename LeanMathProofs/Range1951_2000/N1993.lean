import Mathlib
/-! Das–Djaljapayan–Lin–Yu, EJC33(4) (2026) P4.37, Definition1 p2 and Theorem3 p3. Exact limited scope: Actual four-dimensional Boolean cube; integer-scaled weights 24/(t·choose(4,t)), total50=24 H4. Exact tight/nonmaximum samples and all 81 integer coefficient vectors entries −1,0,1 meeting source weight24 vs≤18 dichotomy. No unrestricted arbitrary dimension/real-coefficient theorem. -/
namespace LeanMathProofs.Range1951_2000.N1993

def points : ℕ→List (List ℤ)
| 0=>[[]]
| n+1=>(points n).flatMap fun l=>[0::l,1::l]
def weight4 (p:List ℤ) : ℕ :=
 match p.count 1 with | 0=>0 | 1=>6 | 2=>2 | 3=>2 | _=>6
def dot (c p:List ℤ) := ((c.zip p).map fun (x,y)=>x*y).sum
def weight (c:List ℤ) := (((points 4).filter (fun p=>dot c p=1)).map weight4).sum
def coeffs := (List.range 3).flatMap fun a=>(List.range 3).flatMap fun b=>(List.range 3).flatMap fun c=>(List.range 3).map fun d=>[(a:ℤ)-1,(b:ℤ)-1,(c:ℤ)-1,(d:ℤ)-1]
theorem full_cube_weight : ((points 4).map weight4).sum=50 := by decide
theorem tight_examples : weight [1,1,1,1]=24 ∧ weight [-1,1,1,1]=24 ∧ weight [2,1,1,1]=18 := by decide
theorem finite_stability : coeffs.all (fun c=>if c.sum≥1 then weight c=24 else weight c≤18)=true := by decide

#print axioms LeanMathProofs.Range1951_2000.N1993.full_cube_weight
#print axioms LeanMathProofs.Range1951_2000.N1993.tight_examples
#print axioms LeanMathProofs.Range1951_2000.N1993.finite_stability
end LeanMathProofs.Range1951_2000.N1993

import Mathlib
/-! DML15 (2025), Prop2.1 p68, flattened derangements. Exact finite standard-cycle representations and 123/132-avoidance enumerations, with cycle-length compositions. -/
namespace LeanMathProofs.Range1901_1950.N1935
def splitBy : List ℕ → List ℕ → List (List ℕ)
 | [], _ => []
 | n::ns,p => p.take n :: splitBy ns (p.drop n)
def comp : ℕ→ℕ→List (List ℕ)
 | _,0 => [[]]
 | 0,_+1 => []
 | f+1,n+1 => ((List.range n).map (·+2)).flatMap (fun k=>(comp f (n+1-k)).map (k::·))
def std (cs : List (List ℕ)) : Bool := cs.all (fun c => c.length≥2 && c.all (fun x => c.headD 0≤x)) && decide ((cs.map (fun c=>c.headD 0)).Pairwise (·<·))
def inserts (x : ℕ) : List ℕ → List (List ℕ)
 | [] => [[x]]
 | y::ys => (x::y::ys)::(inserts x ys).map (y::·)
def perms : List ℕ → List (List ℕ)
 | [] => [[]]
 | x::xs => (perms xs).flatMap (inserts x)
def cycles (n : ℕ) : List (List (List ℕ)) := (perms (List.range' 1 n)).flatMap (fun p=>((comp n n).map (fun c=>splitBy c p)).filter std)
def avoids (p : List ℕ) (pattern : Bool) : Bool := (List.range p.length).all (fun i=>(List.range p.length).all (fun j=>(List.range p.length).all (fun k=> !(i<j && j<k && (if pattern then p.getD i 0<p.getD k 0 && p.getD k 0<p.getD j 0 else p.getD i 0<p.getD j 0 && p.getD j 0<p.getD k 0)))))
def cnt (n : ℕ) (pattern : Bool) : ℕ := ((cycles n).filter (fun cs=>avoids cs.flatten pattern)).length
theorem table123 : [cnt 2 false,cnt 3 false,cnt 4 false,cnt 5 false]=[1,1,1,1] := by decide
theorem table132 : [cnt 2 true,cnt 3 true,cnt 4 true,cnt 5 true]=[1,1,2,3] := by decide
theorem source_cycle : [[1,5,4,3,2]] ∈ cycles 5 ∧ avoids [1,5,4,3,2] false=true := by decide
theorem actual_representation_counts : (cycles 2).Nodup ∧ (cycles 3).Nodup ∧ (cycles 4).Nodup ∧ (cycles 5).Nodup ∧ ((cycles 2).length=1 ∧ (cycles 3).length=2 ∧ (cycles 4).length=9 ∧ (cycles 5).length=44) := by decide
#print axioms LeanMathProofs.Range1901_1950.N1935.table123
#print axioms LeanMathProofs.Range1901_1950.N1935.table132
#print axioms LeanMathProofs.Range1901_1950.N1935.source_cycle
#print axioms LeanMathProofs.Range1901_1950.N1935.actual_representation_counts
end LeanMathProofs.Range1901_1950.N1935

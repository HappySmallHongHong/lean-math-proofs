import Mathlib
/-! Cotardo–Gruica–Ravagnani, EJC33(4) (2026) P4.61, Notation1 example p4 and Proposition10/Remark11 pp6–7. Exact limited scope: Actual Ferrers board cells and nonattacking rook placements; exact printed [4,3,3,2,1] placement inv=3, finite max-rook versus diagonal count on three boards and the one-rook diagonal inversion relationship on all source-board cells. No unrestricted general theorem. -/
namespace LeanMathProofs.Range1951_2000.N1996

def board (c:List ℕ) := (c.zipIdx).flatMap fun (h,j)=>(List.range h).map fun i=>(i+1,j+1)
def cut (r p:ℕ×ℕ) : Bool := decide (p.2=r.2 ∧ p.1≤r.1 ∨ p.1=r.1 ∧ p.2≤r.2)
def inv (c:List ℕ) (rs:List (ℕ×ℕ)) := ((board c).filter (fun p=> !(rs.any (fun r=>cut r p)))).length
def rook (l:List (ℕ×ℕ)) : Bool := decide ((l.map Prod.fst).Nodup ∧ (l.map Prod.snd).Nodup)
def subs {α:Type} : List α→List (List α)
| []=>[[]]
| x::xs=>let s:=subs xs;s++s.map (x::·)
def deg (c:List ℕ) := (((subs (board c)).filter rook).map List.length).foldl max 0
def diag (c:List ℕ) (d:ℕ) := ((board c).filter (fun (i,j)=>i+j=d+1)).length
theorem printed_rooks : inv [4,3,3,2,1] [(2,4),(3,2),(4,1)]=3 ∧ rook [(2,4),(3,2),(4,1)]=true := by decide
theorem diagonal_rook_small : ([[2,2],[3,2,1],[3,3,1]]:List (List ℕ)).all (fun c=>deg c=((List.range 9).map (diag c)).foldl max 0)=true := by decide

theorem rook_diagonal_relation : (board [4,3,3,2,1]).all (fun p=>inv [4,3,3,2,1] [p]+p.1+p.2-1=(board [4,3,3,2,1]).length)=true := by decide
#print axioms LeanMathProofs.Range1951_2000.N1996.rook_diagonal_relation
#print axioms LeanMathProofs.Range1951_2000.N1996.printed_rooks
#print axioms LeanMathProofs.Range1951_2000.N1996.diagonal_rook_small
end LeanMathProofs.Range1951_2000.N1996

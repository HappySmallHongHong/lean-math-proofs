import Mathlib.Tactic
import Mathlib.Data.Fintype.Basic

set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
/-! HMMT Feb 2025 Guts Q13.
    Primary: https://hmmt-archive.s3.amazonaws.com/tournaments/2025/feb/guts/problems.pdf#page=2
    Official solution: https://hmmt-archive.s3.amazonaws.com/tournaments/2025/feb/guts/solutions.pdf#page=5
    Original mathematical formalization. -/
namespace LeanMathProofs.Range1751_1800.N1770
open BigOperators

def words : ℕ→ℕ→List (List ℕ)
  | 0,_ => [[]]
  | k+1,lo => (List.range (10-lo)).flatMap fun d => (words k (lo+d)).map fun t => (lo+d)::t
def decimal (ds : List ℕ) : ℕ := ds.foldl (fun n d=>10*n+d) 0
def good (ds : List ℕ) : Bool := decide (0<decimal ds ∧ decimal ds%11=0)
def subtotal (d : ℕ) : ℕ := ((words 5 d).filter fun t=>good (d::t)).length
theorem word_spec (k lo : ℕ) (d : ℕ) (t : List ℕ) : d::t ∈ words (k+1) lo ↔ lo≤d ∧ d<10 ∧ t∈words k d := by
  simp only [words,List.mem_flatMap,List.mem_range,List.mem_map]
  constructor
  · rintro ⟨x,hx,y,hy,he⟩
    injection he with e1 e2
    subst d; subst t; exact ⟨by omega,by omega,hy⟩
  · rintro ⟨hlo,hd,ht⟩
    refine ⟨d-lo,by omega,t,?_,?_⟩
    · simpa [show lo+(d-lo)=d by omega] using ht
    · simp [show lo+(d-lo)=d by omega]
theorem counts : (List.range 10).map subtotal = [54,45,36,28,21,15,10,6,3,1] := by decide
#print axioms word_spec
theorem answer : ((List.range 10).map subtotal).sum=219 := by rw [counts]; decide
#print axioms counts
def numbers : List ℕ := (List.range 10).flatMap fun d => ((words 5 d).filter fun t=>good (d::t)).map fun t=>decimal (d::t)
def table : List ℕ := [11,22,33,44,55,66,77,88,99,1111,1122,1133,1144,1155,1166,1177,1188,1199,2222,2233,2244,2255,2266,2277,2288,2299,3333,3344,3355,3366,3377,3388,3399,4444,4455,4466,4477,4488,4499,5555,5566,5577,5588,5599,6666,6677,6688,6699,7777,7788,7799,8888,8899,9999,111111,111122,111133,111144,111155,111166,111177,111188,111199,112222,112233,112244,112255,112266,112277,112288,112299,113333,113344,113355,113366,113377,113388,113399,114444,114455,114466,114477,114488,114499,115555,115566,115577,115588,115599,116666,116677,116688,116699,117777,117788,117799,118888,118899,119999,222222,222233,222244,222255,222266,222277,222288,222299,223333,223344,223355,223366,223377,223388,223399,224444,224455,224466,224477,224488,224499,225555,225566,225577,225588,225599,226666,226677,226688,226699,227777,227788,227799,228888,228899,229999,333333,333344,333355,333366,333377,333388,333399,334444,334455,334466,334477,334488,334499,335555,335566,335577,335588,335599,336666,336677,336688,336699,337777,337788,337799,338888,338899,339999,444444,444455,444466,444477,444488,444499,445555,445566,445577,445588,445599,446666,446677,446688,446699,447777,447788,447799,448888,448899,449999,555555,555566,555577,555588,555599,556666,556677,556688,556699,557777,557788,557799,558888,558899,559999,666666,666677,666688,666699,667777,667788,667799,668888,668899,669999,777777,777788,777799,778888,778899,779999,888888,888899,889999,999999]
theorem table_exact : numbers=table := by decide
theorem distinct_numbers : numbers.Nodup := by rw [table_exact]; decide
theorem exact_count : numbers.length=219 := by rw [table_exact]; decide
#print axioms answer
#print axioms table_exact
#print axioms distinct_numbers
#print axioms exact_count

end LeanMathProofs.Range1751_1800.N1770

import Mathlib.Tactic
set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
namespace LeanMathProofs.Range1951_2000.N1970
open BigOperators

/-! HMMT Nov 2026 Theme Q7 abstract binary choices on a path; endpoints forced. -/
def words : ℕ→List (List Bool)
 | 0=>[[]]
 | n+1=>(words n).flatMap fun l=>[false::l,true::l]
def mutualCount : List Bool→ℕ
 | a::b::l => (if a && !b then 1 else 0)+mutualCount (b::l)
 | _=>0
theorem words_length (n:ℕ) : (words n).length=2^n := by
 induction n with
 | zero => rfl
 | succ n ih =>
  simp [words,List.length_flatMap,ih,pow_succ]
theorem words_spec (n:ℕ) (l:List Bool) : l∈words n ↔ l.length=n := by
 induction n generalizing l with
 | zero => simp [words]
 | succ n ih =>
  cases l with
  | nil=>simp[words]
  | cons a l=> cases a <;> simp [words,List.mem_flatMap,ih]
theorem favorable : ((words 8).filter fun w=>mutualCount (true::w++[false])==3).length=126 := by decide
theorem probability : (126:ℚ)/2^8=63/128 := by norm_num
theorem words_nodup : (words 8).Nodup := by decide
#print axioms words_length
#print axioms words_spec
#print axioms favorable
#print axioms probability
#print axioms words_nodup
end LeanMathProofs.Range1951_2000.N1970

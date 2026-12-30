import Mathlib.Tactic
set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
namespace LeanMathProofs.Range1951_2000.N1958
open BigOperators

/-! HMMT November 2026 Guts Q11. Ordered six uniform digits from 1 to 6. -/
def decval (l:List ℕ) : ℕ := l.foldl (fun x d=>10*x+d) 0
theorem mod_three (l:List ℕ) (a:ℕ) : (l.foldl (fun x d=>10*x+d) a)%3=(a+l.sum)%3 := by
 induction l generalizing a with
 | nil => simp
 | cons x l ih => simp only [List.foldl_cons,List.sum_cons];rw [ih];omega
theorem mod_five (a d:ℕ) : (10*a+d)%5=d%5 := by omega
theorem divisibility (a b c d e f:ℕ) (hf:1≤f∧f≤6) :
 15 ∣ (100000*a+10000*b+1000*c+100*d+10*e+f) ↔ f=5 ∧ 3 ∣ a+b+c+d+e+f := by
 omega
def cnt : ℕ→ℕ→ℕ
 | 0,r => if r%3=0 then 1 else 0
 | n+1,r => 2*cnt n r+2*cnt n ((r+1)%3)+2*cnt n ((r+2)%3)
theorem first_step : ∀ r:Fin 3, ((List.range 6).filter (fun d=>(d+1)%3=r.val)).length=2 := by decide
theorem residue_count : ∀ r:Fin 3, cnt 5 r.val=2592 := by decide
theorem probability : (cnt 5 2 : ℚ)/6^6=1/18 := by have h:=residue_count 2; change cnt 5 2=2592 at h;rw [h];norm_num

def actualCount : ℕ→ℕ→ℕ
 | 0,r=>if r%3=0 then 1 else 0
 | n+1,r=>actualCount n ((r+1)%3)+actualCount n ((r+2)%3)+actualCount n (r%3)+actualCount n ((r+1)%3)+actualCount n ((r+2)%3)+actualCount n (r%3)
theorem grouped (n r:ℕ) (hr:r<3) : actualCount n r=cnt n r := by
 induction n generalizing r with
 | zero=>rfl
 | succ n ih =>
   have h0:r%3=r:=Nat.mod_eq_of_lt hr
   simp only [actualCount,cnt]
   rw [ih _ (Nat.mod_lt _ (by decide)),ih _ (Nat.mod_lt _ (by decide)),ih _ (Nat.mod_lt _ (by decide)),h0]
   omega
theorem exact_favorable : actualCount 5 2=2592 := by
 rw [grouped 5 2 (by decide)];exact residue_count 2
#print axioms mod_three
#print axioms mod_five
#print axioms divisibility
#print axioms first_step
#print axioms residue_count
#print axioms probability
#print axioms grouped
#print axioms exact_favorable
end LeanMathProofs.Range1951_2000.N1958

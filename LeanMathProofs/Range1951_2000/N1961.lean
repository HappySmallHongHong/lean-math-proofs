import Mathlib
set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
namespace LeanMathProofs.Range1951_2000.N1961
/-! HMMT Nov 2026 Guts Q26. Ordered rows represented by their two selected columns. -/
def pairs : List (Fin 5 × Fin 5) := [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
theorem pairs_exact : ∀ a b:Fin 5, (a,b)∈pairs ↔ a<b := by decide
theorem pairs_nodup : pairs.Nodup := by decide
def deg (r:Fin 5×Fin 5) (i:Fin 5):ℕ := if i=r.1 ∨ i=r.2 then 1 else 0
def update (s:Fin 5→ℕ) (r:Fin 5×Fin 5) : Fin 5→ℕ := fun i=>s i+deg r i
def ok (s:Fin 5→ℕ):Bool := (List.finRange 5).all fun i=>s i≤2
def done (s:Fin 5→ℕ):Bool := (List.finRange 5).all fun i=>s i==2
def go : ℕ→(Fin 5→ℕ)→List (Fin 5×Fin 5)→Bool→Bool→ℕ
 | 0,s,_used,rep,want=>if done s && (!want || rep) then 1 else 0
 | n+1,s,used,rep,want=>(pairs.map fun r=>let t:=update s r; if ok t then go n t (r::used) (rep || decide (r∈used)) want else 0).sum
def bucket (r:Fin 5×Fin 5) (want:Bool):ℕ := go 4 (update (fun _=>0) r) [r] false want
theorem no_prune_loss (s:Fin 5→ℕ) (r:Fin 5×Fin 5) (h:ok (update s r)=true) : ok s=true := by
 simp only [ok,List.all_eq_true,List.mem_finRange,forall_true_left,decide_eq_true_eq] at *
 intro i;have hh:=h i;unfold update at hh;omega
theorem update_exact (s:Fin 5→ℕ) (r:Fin 5×Fin 5) (i:Fin 5) : update s r i=s i+deg r i := rfl
private theorem cert0 : bucket (0,1) false=204 ∧ bucket (0,1) true=60 := by decide
private theorem cert1 : bucket (0,2) false=204 ∧ bucket (0,2) true=60 := by decide
private theorem cert2 : bucket (0,3) false=204 ∧ bucket (0,3) true=60 := by decide
private theorem cert3 : bucket (0,4) false=204 ∧ bucket (0,4) true=60 := by decide
private theorem cert4 : bucket (1,2) false=204 ∧ bucket (1,2) true=60 := by decide
private theorem cert5 : bucket (1,3) false=204 ∧ bucket (1,3) true=60 := by decide
private theorem cert6 : bucket (1,4) false=204 ∧ bucket (1,4) true=60 := by decide
private theorem cert7 : bucket (2,3) false=204 ∧ bucket (2,3) true=60 := by decide
private theorem cert8 : bucket (2,4) false=204 ∧ bucket (2,4) true=60 := by decide
private theorem cert9 : bucket (3,4) false=204 ∧ bucket (3,4) true=60 := by decide
theorem counts : (pairs.map (fun r=>bucket r false)).sum=2040 ∧ (pairs.map (fun r=>bucket r true)).sum=600 := by
  simp only [pairs,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,cert0.1,cert0.2,cert1.1,cert1.2,cert2.1,cert2.2,cert3.1,cert3.2,cert4.1,cert4.2,cert5.1,cert5.2,cert6.1,cert6.2,cert7.1,cert7.2,cert8.1,cert8.2,cert9.1,cert9.2]
  decide
theorem ratio : (600:ℚ)/2040=5/17 := by norm_num
#print axioms pairs_exact
#print axioms pairs_nodup
#print axioms no_prune_loss
#print axioms update_exact
#print axioms counts
#print axioms ratio
end LeanMathProofs.Range1951_2000.N1961

import Mathlib

namespace LeanMathProofs.Range1601_1650.N1602

/-- Ordered normalized points 0,a,b,c,16. The largest distance is 16
because the unknown positive distance is at most 15. -/
def distances (a b c : ℕ) : List ℕ :=
  [a,b,c,16,b-a,c-a,16-a,c-b,16-b,16-c]

def target (n : ℕ) : List ℕ :=
  [2,3,4,5,7,9,11,13,16,n]

def feasible (n : ℕ) : Bool :=
  (List.range 13).any fun i =>
    (List.range (13-i)).any fun j =>
      (List.range (13-i-j)).any fun k =>
        let a := i+1
        let b := i+j+2
        let c := i+j+k+3
        decide ((distances a b c).Perm (target n))

theorem normalized_criterion (n : ℕ) :
    feasible n=true ↔ ∃ a b c : ℕ, 0<a ∧ a<b ∧ b<c ∧ c<16 ∧
      (distances a b c).Perm (target n) := by
  unfold feasible
  simp only [List.any_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨i,hi,j,hj,k,hk,h⟩
    exact ⟨i+1,i+j+2,i+j+k+3,by omega,by omega,by omega,by omega,h⟩
  · rintro ⟨a,b,c,ha,hb,hc,hd,h⟩
    refine ⟨a-1,by omega,b-a-1,by omega,c-b-1,by omega,?_⟩
    have hx : a-1+1=a := by omega
    have hy : a-1+(b-a-1)+2=b := by omega
    have hz : a-1+(b-a-1)+(c-b-1)+3=c := by omega
    rwa [hx,hy,hz]

set_option maxHeartbeats 5000000 in
theorem answer (n : Fin 15) :
    feasible (n.val+1)=true ↔ (n.val+1=2 ∨ n.val+1=6 ∨ n.val+1=12) := by
  fin_cases n <;> decide

#print axioms normalized_criterion
#print axioms answer
end LeanMathProofs.Range1601_1650.N1602

import Mathlib

namespace LeanMathProofs.Range1551_1600.N1596

/-- The kth block of the given digit string. -/
def block (k : ℕ) : List ℕ := [1,2,3,4] ++ List.replicate k 5

def blocks : ℕ → List ℕ
  | 0 => []
  | n+1 => blocks n ++ block (n+1)

def len : ℕ → ℕ
  | 0 => 0
  | n+1 => len n + 4 + (n+1)

def tsum : ℕ → ℕ
  | 0 => 0
  | n+1 => tsum n + 10 + 5*(n+1)

theorem len_correct (n : ℕ) : (blocks n).length = len n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [blocks, block, List.length_append, List.length_cons, List.length_nil,
      List.length_replicate, ih, len]
    omega

theorem sum_correct (n : ℕ) : (blocks n).sum = tsum n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [blocks, block, List.sum_append,List.sum_replicate,ih,tsum]
    omega

theorem prefix_stable (k : ℕ) : (blocks (60+k)).take 2026 = (blocks 60).take 2026 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 60+(k+1)=60+k+1 by omega, blocks]
    rw [List.take_append_of_le_length]
    · exact ih
    · rw [len_correct]
      have hl (n : ℕ) : len (60+n) ≥ len 60 := by
        induction n with
        | zero => simp
        | succ n hin => rw [show 60+(n+1)=60+n+1 by omega,len]; omega
      have h60 : len 60=2070 := by decide
      have h:=hl k
      omega

theorem prefix_sum : ((blocks 60).take 2026).sum = 9530 := by
  have hlen : (blocks 59).length=2006 := by rw [len_correct]; decide
  have hs : (blocks 59).sum = tsum 59 := sum_correct 59
  rw [show blocks 60 = blocks 59 ++ block 60 by rfl]
  rw [show 2026=(blocks 59).length+20 by omega,List.take_append,List.sum_append,hs]
  have hsmall : ((block 60).take 20).sum=90 := by decide
  rw [hsmall]
  decide

theorem answer : 9530%10+9530/10%10+9530/100%10+9530/1000%10=17 := by decide

#print axioms len_correct
#print axioms sum_correct
#print axioms prefix_stable
#print axioms prefix_sum
#print axioms answer

end LeanMathProofs.Range1551_1600.N1596

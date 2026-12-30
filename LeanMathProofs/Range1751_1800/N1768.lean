import Mathlib

set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
/-! HMMT Feb 2025 Guts Q8.
    Primary: https://hmmt-archive.s3.amazonaws.com/tournaments/2025/feb/guts/problems.pdf#page=1
    Official solution: https://hmmt-archive.s3.amazonaws.com/tournaments/2025/feb/guts/solutions.pdf#page=3
    Original mathematical formalization. -/
namespace LeanMathProofs.Range1751_1800.N1768
open BigOperators

def black (r c : ℕ) : ℕ := (r*c+1)/2
theorem size_iff (r c : ℕ) : black r c=41 ↔ r*c=81 ∨ r*c=82 := by
  unfold black; omega
def pairs : List (ℕ × ℕ) := (List.range 83).flatMap fun r =>
  ([81,82].filterMap fun n => if 0<r ∧ n%r=0 then some (r,n/r) else none)
theorem pair_mem (r c : ℕ) (hr:0<r) (hc:0<c) : (r,c) ∈ pairs ↔ black r c=41 := by
  rw [size_iff]
  simp only [pairs,List.mem_flatMap,List.mem_range,List.mem_filterMap,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ⟨v,hv,n,hn,he⟩
    split at he
    · rename_i h; injection he with he; cases he; rw [Nat.mul_comm, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h.2)]; exact hn
    · contradiction
  · intro h
    have hrle : r≤r*c := by exact Nat.le_mul_of_pos_right r hc
    refine ⟨r,by omega,r*c, h, ?_⟩
    simp [hr, Nat.mul_mod_right, Nat.mul_div_cancel_left _ hr]
theorem count : pairs.length=9 := by decide
#print axioms size_iff
#print axioms pair_mem
#print axioms count

end LeanMathProofs.Range1751_1800.N1768

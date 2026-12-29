import Mathlib
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace LeanMathProofs.Range1501_1550.N1537

def leftSum (k : ℕ) : ZMod 10 := 2^k+3^k
def rightSum (k : ℕ) : ZMod 10 := 8^(2026*k)+9^(2026*k)

theorem left_cycle (k : ℕ) (hk : 0<k) : leftSum (k+4)=leftSum k := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  unfold leftSum
  rw [show n+1+4=n+5 by omega, pow_add,pow_add,pow_succ,pow_succ]
  congr 1

theorem pow_period (a : ZMod 10) (ha : a^5=a) (n : ℕ) (hn : 0<n) :
    a^n = a^((n-1)%4+1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n≤4
    · have he : (n-1)%4+1=n := by omega
      rw [he]
    · have h0 : 0<n-4 := by omega
      have hlt : n-4<n := by omega
      obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n-4≠0)
      have he : n=j+5 := by omega
      calc
        a^n = a^(j+5) := by rw [he]
        _ = a^j*a^5 := by rw [pow_add]
        _ = a^j*a := by rw [ha]
        _ = a^(n-4) := by rw [hj,pow_succ]
        _ = a^(((n-4)-1)%4+1) := ih (n-4) hlt h0
        _ = a^((n-1)%4+1) := by congr 1; omega

theorem right_reduce (k : ℕ) (hk : 0<k) :
    rightSum k = (8:ZMod 10)^((2026*k-1)%4+1)+(9:ZMod 10)^((2026*k-1)%4+1) := by
  unfold rightSum
  rw [pow_period 8 (by decide : (8:ZMod 10)^5=8) _ (by omega),
      pow_period 9 (by decide : (9:ZMod 10)^5=9) _ (by omega)]

theorem right_cycle (k : ℕ) (hk : 0<k) : rightSum (k+4)=rightSum k := by
  rw [right_reduce _ (by omega),right_reduce k hk]
  have he : (2026*(k+4)-1)%4+1=(2026*k-1)%4+1 := by omega
  rw [he]

theorem characterize (k : ℕ) (hk : 0<k) :
  leftSum k=rightSum k ↔ k%4≠2 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases h : k<5
    · rw [right_reduce k hk]
      interval_cases k <;> decide
    · have h0 : 0<k-4 := by omega
      have hlt : k-4<k := by omega
      have el := left_cycle (k-4) h0
      have er := right_cycle (k-4) h0
      rw [show k-4+4=k by omega] at el er
      rw [el,er,ih (k-4) hlt h0]
      omega

def accepted : List ℕ := (List.range 51).filter (fun k => decide (0<k ∧ k%4≠2))
theorem accepted_member (k : ℕ) :
    k ∈ accepted ↔ 0<k ∧ k≤50 ∧ leftSum k=rightSum k := by
  simp only [accepted,List.mem_filter,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨hk,hk0,hm⟩
    exact ⟨hk0,by omega,(characterize k hk0).mpr hm⟩
  · rintro ⟨hk0,hk,hm⟩
    exact ⟨by omega,hk0,(characterize k hk0).mp hm⟩

theorem count_accepted : accepted.length=37 := by decide
#print axioms left_cycle
#print axioms pow_period
#print axioms right_reduce
#print axioms right_cycle
#print axioms characterize
#print axioms count_accepted

#print axioms accepted_member

end LeanMathProofs.Range1501_1550.N1537

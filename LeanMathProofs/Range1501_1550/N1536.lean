import Mathlib
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace LeanMathProofs.Range1501_1550.N1536

/-- Four-step periodicity of the sum of units digits. -/
theorem cycle (n : ℕ) (hn : 0<n) :
    (4:ZMod 10)^(n+4)+(8:ZMod 10)^(n+4) =
    (4:ZMod 10)^n+(8:ZMod 10)^n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [show k+1+4=k+5 by omega, pow_add, pow_add, pow_succ, pow_succ]
  congr 1

/-- Characterization modulo four, with exponent zero excluded. -/
theorem characterize (n : ℕ) (hn : 0<n) :
  (4:ZMod 10)^n+(8:ZMod 10)^n=0 ↔ n%4=2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n<5
    · interval_cases n <;> decide
    · have h0 : 0<n-4 := by omega
      have hlt : n-4<n := by omega
      have eq := cycle (n-4) h0
      rw [show n-4+4=n by omega] at eq
      rw [eq,ih (n-4) hlt h0]
      omega

def accepted : List ℕ := (List.range 2027).filter (fun n => decide (0<n ∧ n%4=2))
theorem accepted_member (n : ℕ) :
    n ∈ accepted ↔ 0<n ∧ n≤2026 ∧ (4:ZMod 10)^n+(8:ZMod 10)^n=0 := by
  simp only [accepted,List.mem_filter,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨hn,hn0,hm⟩
    exact ⟨hn0,by omega,(characterize n hn0).mpr hm⟩
  · rintro ⟨hn0,hn,hm⟩
    exact ⟨by omega,hn0,(characterize n hn0).mp hm⟩

theorem count_accepted : accepted.length=507 := by decide
#print axioms cycle
#print axioms characterize
#print axioms count_accepted

#print axioms accepted_member

end LeanMathProofs.Range1501_1550.N1536

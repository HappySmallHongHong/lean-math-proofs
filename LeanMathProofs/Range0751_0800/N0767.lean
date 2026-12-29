import Mathlib.Tactic
namespace LeanMathProofs.Range0751_0800.N0767
theorem solution (r c : ℕ) (hr : 0<r) (hc : 0<c)
    (h : r*c=14*r+10*c+3) : 567≤r*c := by
  have hr' : 10<r := by
    by_contra! hbad
    have hle := Nat.mul_le_mul_right c hbad
    omega
  have hc' : 14<c := by
    by_contra! hbad
    have hle := Nat.mul_le_mul_left r hbad
    omega
  let u := r-10
  let v := c-14
  have hu : 0<u := by dsimp [u]; omega
  have hv : 0<v := by dsimp [v]; omega
  have hur : u+10=r := by dsimp [u]; omega
  have hvc : v+14=c := by dsimp [v]; omega
  have huv : u*v=143 := by
    nlinarith [congrArg (fun t : ℕ => t*c) hur,
      congrArg (fun t : ℕ => u*t) hvc]
  have hb : u≤143 := by
    have hle := Nat.mul_le_mul_left u (show 1≤v by omega)
    omega
  have ht : 284≤14*u+10*v := by
    interval_cases u <;> omega
  omega
theorem attained : ∃ r c : ℕ, 0<r ∧ 0<c ∧ r*c=14*r+10*c+3 ∧ r*c=567 := by
  exact ⟨21,27,by decide,by decide,by decide,by decide⟩
#print axioms solution
#print axioms attained
end LeanMathProofs.Range0751_0800.N0767

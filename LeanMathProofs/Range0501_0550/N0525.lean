import Mathlib.Tactic

namespace LeanMathProofs.Range0501_0550.N0525

/-- Every threshold admits a larger positive integer whose self-power
is a sum of two strictly positive cubes. -/
theorem arbitrarily_large (N : ℕ) : ∃ k a b : ℕ, N<k ∧ 0<a ∧ 0<b ∧ k^k=a^3+b^3 := by
  let t := 3*N+2
  let k := 2*t^3
  have ht : 0<t := by dsimp [t]; omega
  have hN : N<k := by
    have hn : N<t := by dsimp [t]; omega
    have hp : t≤t^3 := Nat.le_self_pow (by decide) t
    dsimp [k]; omega
  have hkMod : k%3=1 := by
    have htm : t%3=2 := by dsimp [t]; omega
    dsimp [k]
    rw [Nat.mul_mod,Nat.pow_mod,htm]
  let m := k/3
  have he : k = 3*m+1 := by dsimp [m]; omega
  let a := t*k^m
  have ha : 0<a := by dsimp [a,k]; positivity
  refine ⟨k,a,a,hN,ha,ha,?_⟩
  calc
    k^k = k^(3*m+1) := congrArg (fun n => k^n) he
    _ = k^(3*m)*k := by rw [pow_succ]
    _ = (k^m)^3*(2*t^3) := by rw [Nat.mul_comm 3 m,pow_mul]
    _ = a^3+a^3 := by dsimp [a]; ring

#print axioms arbitrarily_large
end LeanMathProofs.Range0501_0550.N0525

import Mathlib
namespace LeanMathProofs.Range1401_1450.N1406
open Finset
theorem even_weighted_binomial_sum (n k : ℕ) (_hn : 1≤n) (hk : 1≤k) :
    (∑ i ∈ range n, 2*(i+1)*Nat.choose (2*(i+1)+k-1) (2*k-1)) =
      k*Nat.choose (2*n+k+1) (2*k+1) := by
  clear _hn
  induction n with
  | zero =>
    simp only [range_zero, sum_empty, mul_zero, zero_add]
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    let N := 2*n+k+1
    let j := 2*k-1
    have hN : 2*(n+1)+k-1=N := by dsimp [N]; omega
    have hN' : 2*(n+1)+k+1=N+2 := by dsimp [N]; omega
    have hj : 2*k+1=j+2 := by dsimp [j]; omega
    have hj' : j+1=2*k := by dsimp [j]; omega
    rw [hN,hN',hj]
    have h1 := Nat.succ_mul_choose_eq N j
    have h2 := Nat.choose_succ_right_eq N j
    have hpas : Nat.choose (N+2) (j+2) =
        Nat.choose N (j+2)+Nat.choose N (j+1)+Nat.choose (N+1) (j+1) := by
      rw [Nat.choose_succ_succ' (N+1) (j+1), Nat.choose_succ_succ' N (j+1)]
      ring
    rw [hpas]
    change k*Nat.choose N (j+2)+2*(n+1)*Nat.choose N j = _
    by_cases hh : j ≤ N
    · have hNj : N-j+j=N := Nat.sub_add_cancel hh
      have he : N+1+(N-j)=4*(n+1) := by dsimp [N,j] at *; omega
      change (N+1)*Nat.choose N j = Nat.choose (N+1) (j+1)*(j+1) at h1
      have H1 : (N+1)*Nat.choose N j = Nat.choose (N+1) (j+1)*(2*k) := by simpa only [← hj'] using h1
      have H2 : Nat.choose N (j+1)*(2*k) = Nat.choose N j*(N-j) := by simpa only [← hj'] using h2
      nlinarith [congrArg (fun x : ℕ => x * Nat.choose N j) he]
    · have hzero : Nat.choose N j=0 := Nat.choose_eq_zero_of_lt (by omega)
      have hzero1 : Nat.choose N (j+1)=0 := Nat.choose_eq_zero_of_lt (by omega)
      have hzero2 : Nat.choose (N+1) (j+1)=0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hzero,hzero1,hzero2]
#print axioms even_weighted_binomial_sum
end LeanMathProofs.Range1401_1450.N1406

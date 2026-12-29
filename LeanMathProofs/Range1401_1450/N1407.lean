import Mathlib
namespace LeanMathProofs.Range1401_1450.N1407
open Finset
theorem weighted_binomial_sum (n k : ℕ) (_hn : 1≤n) (hk : 1≤k) :
    (2*k+1)*(∑ i ∈ range n, (i+1)*Nat.choose (i+k) (2*k-1)) =
      k*(2*n+1)*Nat.choose (n+k) (2*k) := by
  clear _hn
  induction n with
  | zero =>
    simp only [range_zero,sum_empty,mul_zero,zero_add]
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp
  | succ n ih =>
    rw [Finset.sum_range_succ,mul_add,ih]
    let N := n+k
    let j := 2*k-1
    have hN : n+1+k=N+1 := by dsimp [N]; omega
    have hj : 2*k=j+1 := by dsimp [j]; omega
    rw [hN,hj,Nat.choose_succ_succ']
    rw [show j+1-1=j by omega, show j+1+1=2*k+1 by omega]
    change k*(2*n+1)*Nat.choose N (j+1)+(2*k+1)*((n+1)*Nat.choose N j) =
      k*(2*(n+1)+1)*(Nat.choose N j+Nat.choose N (j+1))
    have hh := Nat.choose_succ_right_eq N j
    have H : Nat.choose N (j+1)*(2*k) = Nat.choose N j*(N-j) := by simpa only [hj] using hh
    by_cases h : j≤N
    · have he : (N-j)+k*(2*(n+1)+1)=(2*k+1)*(n+1) := by
        have hn' := Nat.sub_add_cancel h
        dsimp [N,j] at *
        nlinarith
      nlinarith [congrArg (fun x : ℕ => x*Nat.choose N j) he]
    · have h0 : Nat.choose N j=0 := Nat.choose_eq_zero_of_lt (by omega)
      have h1 : Nat.choose N (j+1)=0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [h0,h1]
#print axioms weighted_binomial_sum
end LeanMathProofs.Range1401_1450.N1407

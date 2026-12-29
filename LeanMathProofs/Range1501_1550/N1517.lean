import Mathlib
namespace LeanMathProofs.Range1501_1550.N1517
open scoped BigOperators
def partialSum (a : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, a (i+1)
theorem partial_succ (a : ℕ → ℕ) (n : ℕ) : partialSum a (n+1) = partialSum a n+a (n+1) := by
  simp [partialSum, Finset.sum_range_succ]
theorem local_iff_global (a : ℕ → ℕ) (k : ℕ) :
    (∀ n, partialSum a (2*n)=k*partialSum a n) ↔
    ∀ n, 1≤n → a (2*n-1)+a (2*n)=k*a n := by
  constructor
  · intro h n hn
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have h1 := h (m+1)
    have h0 := h m
    have e1 : 2*(m+1)=2*m+1+1 := by omega
    have e2 : 2*(m+1)-1=2*m+1 := by omega
    rw [e1,partial_succ,partial_succ,partial_succ,h0,Nat.mul_add] at h1
    rw [e2,e1]
    change a (2*m+1)+a (2*m+1+1)=k*a (m+1)
    omega
  · intro h n
    induction n with
    | zero => simp [partialSum]
    | succ m ih =>
      have hh := h (m+1) (by omega)
      have e1 : 2*(m+1)=2*m+1+1 := by omega
      have e2 : 2*(m+1)-1=2*m+1 := by omega
      rw [e2,e1] at hh
      rw [e1,partial_succ,partial_succ,partial_succ,ih,Nat.mul_add]
      omega
theorem k_two_constant (a : ℕ → ℕ) (hm : Monotone a)
    (h : ∀ n, partialSum a (2*n)=2*partialSum a n) : ∀ n, 1≤n → a n=a 1 := by
  have hh := (local_iff_global a 2).mp h
  have H2 := hh 1 (by decide)
  norm_num at H2
  intro n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n=1
    · simp [h1]
    · by_cases h2 : n=2
      · rw [h2]; omega
      · let m := (n+1)/2
        have hm1 : 1 ≤ m := by dsimp [m];omega
        have hmn : m < n := by dsimp [m];omega
        have he := hh m hm1
        have ha := hm (show m ≤ 2*m-1 by omega)
        have hb := hm (show m ≤ 2*m by omega)
        have hA : a (2*m-1)=a m := by omega
        have hB : a (2*m)=a m := by omega
        have hn' : n=2*m-1 ∨ n=2*m := by dsimp [m];omega
        rcases hn' with eq|eq
        · rw [eq,hA,ih m hmn hm1]
        · rw [eq,hB,ih m hmn hm1]
#print axioms local_iff_global
#print axioms k_two_constant
#print axioms partial_succ
end LeanMathProofs.Range1501_1550.N1517

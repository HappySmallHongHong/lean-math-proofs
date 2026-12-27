import Mathlib.Tactic
namespace Batch24.WeightedFibonacciLucasAddition
open scoped BigOperators
-- Perminova et al., JIS 28 (2025), Article 25.8.8, Proposition 1 and Theorem 2's weighted pairing.
-- Generalized Binet coordinates: x≠y, F(n)=(x^n−y^n)/(x−y), L(n)=x^n+y^n.
noncomputable def F (x y : ℝ) (n : ℕ) := (x^n-y^n)/(x-y)
def L (x y : ℝ) (n : ℕ) := x^n+y^n
theorem add (x y : ℝ) (h : x≠y) (m n : ℕ) :
    2*F x y (m+n)=F x y m*L x y n+L x y m*F x y n := by
  unfold F L
  rw [pow_add,pow_add]
  field_simp [sub_ne_zero.mpr h]
  ring
theorem solution (x y : ℝ) (h : x≠y) (k m n : ℕ) (T : ℕ→ℝ)
    (hs : ∀ i≤n,T (n-i)=T i) :
    (∑ i∈Finset.range (n+1), T i)*F x y (k*n+2*m) =
    ∑ i∈Finset.range (n+1), T i*L x y (k*i+m)*F x y (k*(n-i)+m) := by
  let v (i : ℕ) := T i*L x y (k*i+m)*F x y (k*(n-i)+m)
  have hreflect : (∑ i∈Finset.range (n+1),v i)=∑ i∈Finset.range (n+1), T i*F x y (k*i+m)*L x y (k*(n-i)+m) := by
    rw [←Finset.sum_range_reflect v (n+1)]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i≤n := by simpa using Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [v,show n+1-1-i=n-i by omega,hs i hi',show n-(n-i)=i by omega]
    ring
  rw [Finset.sum_mul]
  change _ = ∑ i∈Finset.range (n+1),v i
  have H : 2*(∑ i∈Finset.range (n+1),T i*F x y (k*n+2*m))=
      2*(∑ i∈Finset.range (n+1),v i) := by
    calc
      2*(∑ i∈Finset.range (n+1),T i*F x y (k*n+2*m)) = (∑ i∈Finset.range (n+1),T i*F x y (k*n+2*m))+(∑ i∈Finset.range (n+1),T i*F x y (k*n+2*m)) := by ring
      _ = (∑ i∈Finset.range (n+1),v i)+(∑ i∈Finset.range (n+1),T i*F x y (k*i+m)*L x y (k*(n-i)+m)) := by
        rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        have hi' : i≤n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have he : k*i+m+(k*(n-i)+m)=k*n+2*m := by have Hle := Nat.mul_le_mul_left k hi'; rw [Nat.mul_sub];omega
        have H := add x y h (k*i+m) (k*(n-i)+m)
        rw [he] at H
        dsimp [v]
        linear_combination (T i)*H
      _ = _ := by rw [←hreflect];ring
  linarith
#print axioms add
#print axioms solution
end Batch24.WeightedFibonacciLucasAddition

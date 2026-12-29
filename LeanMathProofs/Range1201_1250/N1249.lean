import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open scoped BigOperators
namespace LeanMathProofs.Range1201_1250.N1249
noncomputable def index {ι : Type*} (s : Finset ι) (d : ι→ℕ) (f : ℕ→ℝ) := ∑ i∈s,f (d i)
noncomputable def poly {ι : Type*} (s : Finset ι) (d : ι→ℕ) (f : ℕ→ℝ) (x : ℝ) :=
  ∑ i∈s,x^(1/f (d i)-1)
/-- Symmetry 13(2), 292, Proposition 7. 
Represent graph products on the common vertex set by their degree functions:
Cartesian, lexicographic, and disjunctive (Cartesian sum), respectively. -/
theorem increasing {ι : Type*} (s : Finset ι) (a b : ι→ℕ) (n m : ℕ)
    (hm : 1≤m) (ha : ∀ i∈s,a i<n)
    (f : ℕ→ℝ) (hf : ∀ k,0<f k) (hmono : Monotone f)
    (x : ℝ) (hx : 0<x) (hx1 : x≤1) :
    let c := fun i => a i+b i
    let l := fun i => m*a i+b i
    let d := fun i => m*a i+n*b i-a i*b i
    index s c f ≤ index s l f ∧ index s l f ≤ index s d f ∧
    poly s c f x ≤ poly s l f x ∧ poly s l f x ≤ poly s d f x := by
  dsimp
  have hc (i : ι) : a i+b i ≤ m*a i+b i := by
    have h := Nat.mul_le_mul_right (a i) hm
    simpa using Nat.add_le_add_right h (b i)
  have hl (i : ι) (hi : i∈s) : m*a i+b i ≤ m*a i+n*b i-a i*b i := by
    have hh : (a i+1)*b i≤n*b i := Nat.mul_le_mul_right _ (ha i hi)
    rw [Nat.add_mul,one_mul] at hh
    omega
  have hp (u v : ℕ) (huv : u≤v) : x^(1/f u-1)≤x^(1/f v-1) := by
    apply Real.rpow_le_rpow_of_exponent_ge hx hx1
    have h := one_div_le_one_div_of_le (hf u) (hmono huv)
    linarith
  exact ⟨Finset.sum_le_sum fun i _ => hmono (hc i),
    Finset.sum_le_sum fun i hi => hmono (hl i hi),
    Finset.sum_le_sum fun i _ => hp _ _ (hc i),
    Finset.sum_le_sum fun i hi => hp _ _ (hl i hi)⟩
theorem decreasing {ι : Type*} (s : Finset ι) (a b : ι→ℕ) (n m : ℕ)
    (hm : 1≤m) (ha : ∀ i∈s,a i<n)
    (f : ℕ→ℝ) (hf : ∀ k,0<f k) (hmono : Antitone f)
    (x : ℝ) (hx : 0<x) (hx1 : x≤1) :
    let c := fun i => a i+b i
    let l := fun i => m*a i+b i
    let d := fun i => m*a i+n*b i-a i*b i
    index s l f ≤ index s c f ∧ index s d f ≤ index s l f ∧
    poly s l f x ≤ poly s c f x ∧ poly s d f x ≤ poly s l f x := by
  dsimp
  have hc (i : ι) : a i+b i ≤ m*a i+b i := by
    have h := Nat.mul_le_mul_right (a i) hm
    simpa using Nat.add_le_add_right h (b i)
  have hl (i : ι) (hi : i∈s) : m*a i+b i ≤ m*a i+n*b i-a i*b i := by
    have hh : (a i+1)*b i≤n*b i := Nat.mul_le_mul_right _ (ha i hi)
    rw [Nat.add_mul,one_mul] at hh
    omega
  have hp (u v : ℕ) (huv : u≤v) : x^(1/f v-1)≤x^(1/f u-1) := by
    apply Real.rpow_le_rpow_of_exponent_ge hx hx1
    have h := one_div_le_one_div_of_le (hf v) (hmono huv)
    linarith
  exact ⟨Finset.sum_le_sum fun i _ => hmono (hc i),
    Finset.sum_le_sum fun i hi => hmono (hl i hi),
    Finset.sum_le_sum fun i _ => hp _ _ (hc i),
    Finset.sum_le_sum fun i hi => hp _ _ (hl i hi)⟩
#print axioms increasing
#print axioms decreasing
end LeanMathProofs.Range1201_1250.N1249

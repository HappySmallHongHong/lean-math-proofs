import Mathlib.Tactic
import Mathlib.Data.Rat.Defs

/-!
CEMC 2025 Euclid, Q9(c).
https://cemc.uwaterloo.ca/sites/default/files/documents/2025/2025EuclidContest.html
For each integer n > 3 we construct two distinct positive integer arithmetic
progressions of length four and common difference 2*n, such that the indicated
cubic has three distinct rational roots.
-/
namespace LeanMathProofs.Range0201_0250.N0247

def poly (m n : ℤ) (x : ℚ) : ℚ :=
  (m - 3*n : ℤ) * x^3 - (m-n : ℤ) * x^2 -
    (m+n : ℤ) * x + (m+3*n : ℤ)

def good (m n : ℤ) : Prop :=
  0 < m - 3*n ∧ m-3*n < m-n ∧ m-n < m+n ∧ m+n < m+3*n ∧
  (m-n)-(m-3*n) = 2*n ∧ (m+n)-(m-n) = 2*n ∧
  (m+3*n)-(m+n) = 2*n ∧
  ∃ x y z : ℚ, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    poly m n x = 0 ∧ poly m n y = 0 ∧ poly m n z = 0

private theorem good_of_square (m n k : ℤ) (hn : 0 < n)
    (hm : 3*n < m) (hk : 0 < k) (hs : m^2-k^2 = 8*n^2) : good m n := by
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  have hmq : 3*(n : ℚ) < m := by exact_mod_cast hm
  have hkq : (0 : ℚ) < k := by exact_mod_cast hk
  have hsq : (m : ℚ)^2-(k : ℚ)^2 = 8*(n : ℚ)^2 := by exact_mod_cast hs
  have hden : (m : ℚ) - 3*n ≠ 0 := by linarith
  have hdenpos : 0 < (m : ℚ) - 3*n := by linarith
  let u : ℚ := (n+k : ℚ)/(m-3*n : ℚ)
  let v : ℚ := (n-k : ℚ)/(m-3*n : ℚ)
  have hq (x : ℚ) : poly m n x =
      (x-1)*(((m:ℚ)-3*n)*x^2-2*n*x-((m:ℚ)+3*n)) := by
    unfold poly
    push_cast
    ring
  have hu : ((m:ℚ)-3*n)*u^2-2*n*u-((m:ℚ)+3*n) = 0 := by
    dsimp [u]
    field_simp [hden]
    linear_combination -((m : ℚ)-3*n)^2*hsq
  have hv : ((m:ℚ)-3*n)*v^2-2*n*v-((m:ℚ)+3*n) = 0 := by
    dsimp [v]
    field_simp [hden]
    linear_combination -((m : ℚ)-3*n)^2*hsq
  have hu1 : (1 : ℚ) ≠ u := by
    intro e
    rw [← e] at hu
    nlinarith
  have hv1 : (1 : ℚ) ≠ v := by
    intro e
    rw [← e] at hv
    nlinarith
  have huv : u ≠ v := by
    intro e
    dsimp [u,v] at e
    apply_fun (fun t : ℚ => t*((m:ℚ)-3*n)) at e
    field_simp [hden] at e
    linarith
  refine ⟨by omega, by omega, by omega, by omega, by ring, by ring, by ring,
    1,u,v,hu1,hv1,huv,?_,?_,?_⟩
  · rw [hq]; ring
  · rw [hq, hu, mul_zero]
  · rw [hq, hv, mul_zero]

theorem solution (n : ℤ) (hn : 3 < n) :
    ∃ m₁ m₂ : ℤ, m₁ ≠ m₂ ∧ good m₁ n ∧ good m₂ n := by
  have hn4 : 4 ≤ n := by omega
  have hprod := mul_nonneg (show 0 ≤ n by omega) (show 0 ≤ n-4 by omega)
  refine ⟨2*n^2+1,n^2+2,?_,?_,?_⟩
  · intro h
    nlinarith
  · apply good_of_square _ _ (2*n^2-1) (by omega)
    · nlinarith
    · nlinarith
    · ring
  · apply good_of_square _ _ (n^2-2) (by omega)
    · nlinarith
    · nlinarith
    · ring

#print axioms solution
end LeanMathProofs.Range0201_0250.N0247

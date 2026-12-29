import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Intervals
/-! COMC 2018 B3, official p.7.
https://cms.math.ca/wp-content/uploads/2024/06/comc2018-official-solutions-en.pdf#page=7 -/
namespace LeanMathProofs.Range0801_0850.N0816
open Finset
def D (a n : ℕ) : ℕ := ∑ i ∈ range n, a*2^i
theorem closedForm (a n : ℕ) : D a n = a*(2^n-1) := by
  induction n with
  | zero => simp [D]
  | succ n ih =>
    unfold D at *
    rw [sum_range_succ,ih,pow_succ]
    have h : 0 < 2^n := by positivity
    have he : (2^n-1)+2^n=2^n*2-1 := by omega
    rw [← mul_add,he]
def Feasible (n : ℕ) : Prop :=
  0<n ∧ ∀ i : ℕ, 1 ≤ i → i ≤ 6 → ∃ a : ℕ, 0<a ∧ D a i=n
theorem lower (n : ℕ) (h : Feasible n) : 9765 ≤ n := by
  rcases h with ⟨hn,h⟩
  have d (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 6) : (2^i-1) ∣ n := by
    obtain ⟨a,_,ha⟩ := h i hi hi'
    exact ⟨a,by rw [←ha,closedForm,Nat.mul_comm]⟩
  have a : 15 ∣ n := d 4 (by decide) (by decide)
  have b : 31 ∣ n := d 5 (by decide) (by decide)
  have c : 63 ∣ n := d 6 (by decide) (by decide)
  have e := Nat.lcm_dvd a (Nat.lcm_dvd b c)
  have hdiv : 9765 ∣ n := e
  exact Nat.le_of_dvd hn hdiv
theorem attained : Feasible 9765 := by
  refine ⟨by decide,?_⟩
  intro i hi h6
  interval_cases i <;> first
    | exact ⟨9765,by decide,by decide⟩
    | exact ⟨3255,by decide,by decide⟩
    | exact ⟨1395,by decide,by decide⟩
    | exact ⟨651,by decide,by decide⟩
    | exact ⟨315,by decide,by decide⟩
    | exact ⟨155,by decide,by decide⟩
-- The official worked solution's note misprints 3225 instead of 3255.
theorem source_typo : D 3225 2 = 9675 ∧ D 3255 2 = 9765 := by decide
#print axioms source_typo
#print axioms closedForm
#print axioms lower
#print axioms attained
end LeanMathProofs.Range0801_0850.N0816

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! Local correction to the unnumbered lemma, p.157, of
"A unitary approach to some classical inequalities", JMI 7 (2013) 151–159.
The source matrix has diagonal n*a_i² and off-diagonal −a_i*a_j, n≥2.
It is always positive semidefinite; it is positive definite exactly when every a_i is nonzero.
https://files.ele-math.com/articles/jmi-07-14.pdf#page=7 -/
namespace Errata.MarinescuMatrixDefiniteness
open scoped BigOperators
open Finset

def entry {n : ℕ} (a : Fin n → ℝ) (i j : Fin n) : ℝ :=
  if i=j then (n:ℝ)*a i^2 else -(a i*a j)

def quadratic {n : ℕ} (a x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * entry a i j * x j

theorem identity {n : ℕ} (a x : Fin n → ℝ) :
    quadratic a x = ((n:ℝ)+1)*(∑ i, (a i*x i)^2) - (∑ i, a i*x i)^2 := by
  unfold quadratic
  have hr (i : Fin n) : (∑ j, x i * entry a i j * x j) =
      ((n:ℝ)+1)*(a i*x i)^2-(a i*x i)*(∑ j, a j*x j) := by
    have h (j : Fin n) : x i * entry a i j * x j =
        (if i=j then ((n:ℝ)+1)*(a i*x i)^2 else 0) - (a i*x i)*(a j*x j) := by
      by_cases hij : i=j
      · subst j; simp [entry]; ring
      · simp [entry,hij]; ring
    simp_rw [h, sum_sub_distrib, ←mul_sum]
    simp [sum_ite_eq]
  simp_rw [hr,sum_sub_distrib,←mul_sum,←sum_mul]
  ring

theorem bound {n : ℕ} (a x : Fin n → ℝ) : (∑ i, (a i*x i)^2) ≤ quadratic a x := by
  have h : (∑ i, a i*x i)^2 ≤ (n:ℝ)*(∑ i, (a i*x i)^2) := by
    simpa using (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) (fun _ => (1:ℝ)) (fun i => a i*x i))
  rw [identity]
  linarith

theorem semidefinite {n : ℕ} (a x : Fin n → ℝ) : 0 ≤ quadratic a x :=
  le_trans (by positivity) (bound a x)

def PositiveDefinite {n : ℕ} (a : Fin n → ℝ) : Prop :=
  ∀ x : Fin n → ℝ, (∃ i, x i ≠ 0) → 0 < quadratic a x

theorem definite_iff {n : ℕ} (a : Fin n → ℝ) :
    PositiveDefinite a ↔ ∀ i, a i ≠ 0 := by
  constructor
  · intro h i hi
    let x : Fin n → ℝ := fun j => if j=i then 1 else 0
    have hx : ∃ j, x j ≠ 0 := ⟨i,by simp [x]⟩
    have hq := h x hx
    have hall (j : Fin n) : a j*x j = 0 := by
      by_cases hji : j=i
      · subst j; simp [x,hi]
      · simp [x,hji]
    rw [identity] at hq
    simp_rw [hall] at hq
    simp at hq
  · intro ha x hx
    obtain ⟨i,hi⟩ := hx
    have hp : 0 < (a i*x i)^2 := sq_pos_of_ne_zero (mul_ne_zero (ha i) hi)
    have hb : (a i*x i)^2 ≤ ∑ j, (a j*x j)^2 := by
      exact Finset.single_le_sum (fun j _ => sq_nonneg (a j*x j)) (mem_univ i)
    exact lt_of_lt_of_le (lt_of_lt_of_le hp hb) (bound a x)

theorem counterexample : ¬ PositiveDefinite (fun _ : Fin 2 => (0:ℝ)) := by
  intro h
  have hn := (definite_iff _).mp h 0
  exact hn rfl

#print axioms identity
#print axioms bound
#print axioms semidefinite
#print axioms definite_iff
#print axioms counterexample
end Errata.MarinescuMatrixDefiniteness

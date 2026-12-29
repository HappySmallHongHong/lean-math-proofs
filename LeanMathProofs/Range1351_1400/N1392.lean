import Mathlib.Tactic
/-! Pettitt (1979), nonparametric change-point comparison, signed
cross-pairs between prefix and suffix. Finite two-block statistic;
no claim about p-values or sampling distributions. -/
namespace LeanMathProofs.Range1351_1400.N1392
open Finset

def signCmp (x y : ℤ) : ℤ := if x<y then -1 else if y<x then 1 else 0

def score {m n : ℕ} (a : Fin m→ℤ) (b : Fin n→ℤ) : ℤ :=
  ∑ i, ∑ j, signCmp (a i) (b j)

theorem sign_bounds (x y : ℤ) : -1≤signCmp x y ∧ signCmp x y≤1 := by
  unfold signCmp
  split_ifs <;> omega

theorem swap_sign (x y : ℤ) : signCmp x y = -signCmp y x := by
  unfold signCmp
  split_ifs <;> omega

theorem score_range {m n : ℕ} (a : Fin m→ℤ) (b : Fin n→ℤ) :
    -(m:ℤ)*n≤score a b ∧ score a b≤(m:ℤ)*n := by
  unfold score
  constructor
  · calc
      -(m:ℤ)*n = ∑ i:Fin m, ∑ _j:Fin n, (-1:ℤ) := by simp
      _ ≤ _ := sum_le_sum (fun i _ => sum_le_sum (fun j _ => (sign_bounds (a i) (b j)).1))
  · calc
      _ ≤ ∑ _i:Fin m, ∑ _j:Fin n, (1:ℤ) :=
        sum_le_sum (fun i _ => sum_le_sum (fun j _ => (sign_bounds (a i) (b j)).2))
      _ = (m:ℤ)*n := by simp

theorem separated_blocks {m n : ℕ} {a : Fin m→ℤ} {b : Fin n→ℤ}
    (h : ∀ i j, a i<b j) : score a b= -(m:ℤ)*n := by
  unfold score
  have he : ∀ i : Fin m, ∀ j : Fin n, signCmp (a i) (b j)= -1 := by
    intro i j; simp [signCmp,h i j]
  simp [he]

theorem witness : score (![1,2] : Fin 2→ℤ) (![4,5,6] : Fin 3→ℤ)= -6 := by
  norm_num [score,signCmp,Fin.sum_univ_succ]
#print axioms sign_bounds
#print axioms swap_sign
#print axioms score_range
#print axioms separated_blocks
#print axioms witness
end LeanMathProofs.Range1351_1400.N1392

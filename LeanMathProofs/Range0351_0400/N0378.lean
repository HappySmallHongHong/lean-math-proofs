import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/- L. Tam and H. Hien, JMI 18 (2024), 25–37, Proposition 1,
pp.29–30, https://doi.org/10.7153/jmi-2024-18-02.
The first row is represented by b, remaining rows by a. In fact at least
one remaining row suffices and each column is strictly positive. -/
namespace LeanMathProofs.Range0351_0400.N0378
open scoped BigOperators

theorem solution {n m : ℕ} (hn : 0<n) (hm : 0<m)
    (b : Fin m → ℝ) (a : Fin n → Fin m → ℝ) (p : Fin m → ℝ)
    (hb : ∀ j, 0<b j) (ha : ∀ i j, 0<a i j) (hp : ∀ j, p j<0)
    (h : ∀ j, 0 < (b j)^(p j) - ∑ i, (a i j)^(p j)) :
    (∏ j, b j) - ∑ i, ∏ j, a i j < 0 := by
  let i : Fin n := ⟨0,hn⟩
  have c (j : Fin m) : b j < a i j := by
    have S : (a i j)^(p j) ≤ ∑ k, (a k j)^(p j) :=
      Finset.single_le_sum (fun k _ => Real.rpow_nonneg (ha k j).le _) (Finset.mem_univ i)
    have H : (a i j)^(p j) < (b j)^(p j) := by linarith [h j]
    by_contra! hn
    have := Real.rpow_le_rpow_of_exponent_nonpos (ha i j) hn (hp j).le
    linarith
  have H : (∏ j, b j) < ∏ j, a i j :=
    Finset.prod_lt_prod_of_nonempty (fun j _ => hb j) (fun j _ => c j)
      ⟨⟨0,hm⟩,Finset.mem_univ _⟩
  have S : (∏ j, a i j) ≤ ∑ k, ∏ j, a k j :=
    Finset.single_le_sum (fun k _ => Finset.prod_nonneg fun j _ => (ha k j).le)
      (Finset.mem_univ i)
  linarith
#print axioms solution
end LeanMathProofs.Range0351_0400.N0378

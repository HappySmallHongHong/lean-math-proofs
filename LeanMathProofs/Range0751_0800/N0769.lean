import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
namespace LeanMathProofs.Range0751_0800.N0769
open Finset
noncomputable def t (a r : ℝ) (i : ℕ) := a*r^i
lemma paired_prod (a r : ℝ) (n : ℕ) :
    (∏ i ∈ Finset.range n, t a r i)^2=(a*t a r (n-1))^n := by
  have hreflect := Finset.prod_range_reflect (t a r) n
  calc
    _ = (∏ i ∈ Finset.range n, t a r i)*(∏ i ∈ Finset.range n, t a r (n-1-i)) := by rw [hreflect,pow_two]
    _ = ∏ i ∈ Finset.range n, t a r i * t a r (n-1-i) := by rw [Finset.prod_mul_distrib]
    _ = ∏ _i ∈ Finset.range n, a*t a r (n-1) := by
      apply Finset.prod_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      unfold t
      calc
        a*r^i*(a*r^(n-1-i))=a*(a*(r^i*r^(n-1-i))) := by ring
        _ = a*(a*r^(n-1)) := by rw [← pow_add,show i+(n-1-i)=n-1 by omega]
    _ = _ := by simp
theorem solution (a r : ℝ) (n : ℕ) (_hn : 0<n)
    (hends : a*t a r (n-1)=3)
    (hprod : ∏ i ∈ Finset.range n, t a r i = 59049) : n=20 := by
  have h := paired_prod a r n
  rw [hends,hprod] at h
  have he : (3:ℝ)^n=(3:ℝ)^20 := by rw [←h]; norm_num
  exact pow_right_injective₀ (by norm_num : (0:ℝ)<3) (by norm_num) he
#print axioms solution
end LeanMathProofs.Range0751_0800.N0769

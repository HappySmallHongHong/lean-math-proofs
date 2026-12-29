import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
open scoped BigOperators
namespace LeanMathProofs.Range0701_0750.N0701
def prod (k : ℕ) : ℚ := ∏ i ∈ Finset.range k, (((i:ℚ)+2)^3-1)/(((i:ℚ)+2)^3+1)
theorem telescope (k : ℕ) : prod k = 2*((k:ℚ)^2+3*k+3)/(3*((k:ℚ)+1)*((k:ℚ)+2)) := by
  induction k with
  | zero => norm_num [prod]
  | succ k ih =>
    rw [prod,Finset.prod_range_succ,← prod,ih]
    push_cast
    have hk : 0≤(k:ℚ) := by positivity
    field_simp
    ring
theorem solutions (k n : ℕ) (hn : 0<n) :
    prod k = ((n:ℚ)^3-1)/((n:ℚ)^3+2) ↔ k=3 ∧ n=2 := by
  rw [telescope]
  have hk : 0≤(k:ℚ) := by positivity
  have hnq : (1:ℚ)≤n := by exact_mod_cast hn
  have hden : 0 < (3*((k:ℚ)+1)*((k:ℚ)+2)) := by positivity
  have hden' : 0 < (n:ℚ)^3+2 := by positivity
  constructor
  · intro h
    have hpoly := (div_eq_div_iff (ne_of_gt hden) (ne_of_gt hden')).mp h
    have hk' : 0<k := by
      by_contra! h0
      have e : k=0 := by omega
      simp [e] at hpoly
      nlinarith
    have hk1 : (1:ℚ)≤k := by exact_mod_cast hk'
    have hn2 : n≤2 := by
      by_contra! h3
      have hn3 : (3:ℚ)≤n := by exact_mod_cast h3
      have hn27 : 27≤(n:ℚ)^3 := by nlinarith [pow_le_pow_left₀ (by norm_num : 0≤(3:ℚ)) hn3 3]
      have hupper : 2*((k:ℚ)^2+3*k+3)/(3*((k:ℚ)+1)*((k:ℚ)+2)) ≤ 7/9 := by
        apply (div_le_iff₀ hden).mpr
        nlinarith
      have hlower : (7:ℚ)/9 < ((n:ℚ)^3-1)/((n:ℚ)^3+2) := by
        apply (lt_div_iff₀ hden').mpr
        nlinarith
      linarith
    interval_cases n
    · norm_num at hpoly
      nlinarith
    · norm_num at hpoly
      have : ((k:ℚ)-3)*((k:ℚ)+6)=0 := by nlinarith
      rcases mul_eq_zero.mp this with h|h
      · have e : (k:ℚ)=3 := by linarith
        exact ⟨by exact_mod_cast e,rfl⟩
      · linarith
  · rintro ⟨rfl,rfl⟩; norm_num
#print axioms telescope
#print axioms solutions
end LeanMathProofs.Range0701_0750.N0701

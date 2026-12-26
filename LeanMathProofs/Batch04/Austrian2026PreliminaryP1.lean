import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
namespace Lean60.Batch04.Austrian2026PreliminaryP1
noncomputable def nest (k : ℕ) : ℕ → ℝ
  | 0 => (k:ℝ)^(1/(k:ℝ))
  | m+1 => ((k:ℝ)+nest (k+1) m)^(1/(k:ℝ))
private theorem pow_bound (k : ℕ) (hk : 2≤k) : k+2≤2^k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hh : k≥2
    · have h := ih hh
      rw [pow_succ]
      omega
    · have he : k=1 := by omega
      subst k; decide
private theorem root_bound (k : ℕ) (hk : 2≤k) (z : ℝ) (hz : 0≤z) (hz2 : z<2) :
    0≤((k:ℝ)+z)^(1/(k:ℝ)) ∧ ((k:ℝ)+z)^(1/(k:ℝ))<2 := by
  have hk' : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have hh : (k:ℝ)+2≤(2:ℝ)^k := by exact_mod_cast pow_bound k hk
  have hroot : ((2:ℝ)^k)^(1/(k:ℝ))=2 := by
    rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num : 0≤(2:ℝ))]
    have he : (k:ℝ)*(1/(k:ℝ))=1 := by field_simp
    rw [he,Real.rpow_one]
  refine ⟨Real.rpow_nonneg (by positivity) _,?_⟩
  rw [←hroot]
  exact Real.rpow_lt_rpow (by positivity) (by linarith) (by positivity)
private theorem nest_bound (m k : ℕ) (hk : 2≤k) : 0≤nest k m ∧ nest k m<2 := by
  induction m generalizing k with
  | zero =>
    simpa [nest] using root_bound k hk 0 (by norm_num) (by norm_num)
  | succ m ih =>
    obtain ⟨h0,hlt⟩ := ih (k+1) (by omega)
    simpa [nest] using root_bound k hk (nest (k+1) m) h0 hlt
theorem austrian2026_preliminary_p1 (n : ℕ) (_hn : 2≤n) :
    nest 2 (n-2)<2 := (nest_bound (n-2) 2 (by decide)).2
#print axioms austrian2026_preliminary_p1
end Lean60.Batch04.Austrian2026PreliminaryP1

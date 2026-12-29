import Mathlib.Tactic
/-! CMS COMC 2022 B4, p.7.
https://cms.math.ca/wp-content/uploads/2023/01/COMC2022-official-solutions-en.pdf#page=7
The rational a/(1011-a) is an even integer iff a is one of eight integers. -/
namespace LeanMathProofs.Range0901_0950.N0933
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
def sol (a : ℤ) : Prop := a ≠ 1011 ∧ ∃ k : ℤ, a = 2*k*(1011-a)
theorem classification (a : ℤ) : sol a ↔
    a=0 ∨ a=674 ∨ a=1008 ∨ a=1010 ∨ a=1012 ∨ a=1014 ∨ a=1348 ∨ a=2022 := by
  constructor
  · rintro ⟨ha,k,hk⟩
    have hd : (1011-a) ∣ (1011:ℤ) := ⟨2*k+1, by nlinarith⟩
    have hdn : (1011-a).natAbs ∣ (1011:ℕ) := by
      exact Int.natAbs_dvd_natAbs.mpr hd
    have hh : (1011-a).natAbs ∣ 3*337 := by exact hdn
    obtain ⟨u,v,hu,hv,hprod⟩ := exists_dvd_and_dvd_of_dvd_mul hh
    have hu' := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hu
    have hv' := (Nat.dvd_prime (by decide : Nat.Prime 337)).mp hv
    rcases hu' with rfl|rfl <;> rcases hv' with rfl|rfl <;> norm_num at hprod <;> omega
  · rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
    · exact ⟨by decide,0,by norm_num⟩
    · exact ⟨by decide,1,by norm_num⟩
    · exact ⟨by decide,168,by norm_num⟩
    · exact ⟨by decide,505,by norm_num⟩
    · exact ⟨by decide,-506,by norm_num⟩
    · exact ⟨by decide,-169,by norm_num⟩
    · exact ⟨by decide,-2,by norm_num⟩
    · exact ⟨by decide,-1,by norm_num⟩
theorem rational_model (a : ℤ) : sol a ↔
    a≠1011 ∧ ∃ k : ℤ, (a:ℚ)/(1011-(a:ℚ))=2*(k:ℚ) := by
  constructor
  · rintro ⟨ha,k,hk⟩
    refine ⟨ha,k,?_⟩
    have h : 1011-(a:ℚ)≠0 := by exact_mod_cast (sub_ne_zero.mpr ha.symm)
    apply (div_eq_iff h).2
    exact_mod_cast hk
  · rintro ⟨ha,k,hk⟩
    refine ⟨ha,k,?_⟩
    have h : 1011-(a:ℚ)≠0 := by exact_mod_cast (sub_ne_zero.mpr ha.symm)
    exact_mod_cast (div_eq_iff h).1 hk
#print axioms rational_model
#print axioms classification
end LeanMathProofs.Range0901_0950.N0933

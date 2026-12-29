import Mathlib.Tactic
namespace LeanMathProofs.Range1301_1350.N1336
-- Onphaeng, Khemaratchatakumthorn, Pongsriiam: Integers 25 (2025), A45, Lemma 8 p.13.
-- Integer division forms of both exact real floor/ceiling identities.
theorem solution (q m : ℤ) (hm : 0<m) :
    ⌊(q:ℝ)/(m:ℝ)+(1/2:ℝ)⌋ = (q+m/2)/m ∧
    ⌈(q:ℝ)/(m:ℝ)+(1/2:ℝ)⌉ = -((-q-(m+1)/2)/m) := by
  have hmr : 0 < (m:ℝ) := by exact_mod_cast hm
  have hh : (q:ℝ)/(m:ℝ)+(1/2:ℝ)=((q:ℝ)+(m:ℝ)/2)/(m:ℝ) := by
    have hc : (m:ℝ)/2/(m:ℝ)=1/2 := by
      field_simp [hmr.ne']; ring
    rw [add_div,hc]
  rw [hh]
  constructor
  · let k := (q+m/2)/m
    have A : m*k+(q+m/2)%m=q+m/2 := Int.ediv_add_emod _ _
    have B : 0≤(q+m/2)%m := Int.emod_nonneg _ (by omega)
    have C : (q+m/2)%m≤m-1 := by have := Int.emod_lt_of_pos (q+m/2) hm; omega
    have D : 2*(m/2) ≤ m ∧ m ≤ 2*(m/2)+1 := by omega
    have X : 2*(m*k)≤2*q+m := by omega
    have Y : 2*q+m < 2*(m*k+m) := by omega
    change ⌊((q:ℝ)+(m:ℝ)/2)/(m:ℝ)⌋=k
    apply Int.floor_eq_iff.mpr
    constructor
    · apply (le_div_iff₀ hmr).2
      have X' : (2:ℝ)*((m:ℝ)*(k:ℝ)) ≤ 2*(q:ℝ)+(m:ℝ) := by exact_mod_cast X
      linarith
    · apply (div_lt_iff₀ hmr).2
      have Y' : (2:ℝ)*(q:ℝ)+(m:ℝ) < 2*((m:ℝ)*(k:ℝ)+(m:ℝ)) := by exact_mod_cast Y
      linarith
  · let k := (-q-(m+1)/2)/m
    have A : m*k+(-q-(m+1)/2)%m=-q-(m+1)/2 := Int.ediv_add_emod _ _
    have B : 0≤(-q-(m+1)/2)%m := Int.emod_nonneg _ (by omega)
    have C : (-q-(m+1)/2)%m≤m-1 := by have := Int.emod_lt_of_pos (-q-(m+1)/2) hm; omega
    have D : m ≤ 2*((m+1)/2) ∧ 2*((m+1)/2) ≤ m+1 := by omega
    have X : 2*(-(m*k)-m)<2*q+m := by omega
    have Y : 2*q+m ≤ 2*(-(m*k)) := by omega
    change ⌈((q:ℝ)+(m:ℝ)/2)/(m:ℝ)⌉= -k
    apply Int.ceil_eq_iff.mpr
    constructor
    · apply (lt_div_iff₀ hmr).2
      have X' : 2*(-((m:ℝ)*(k:ℝ))-(m:ℝ)) < 2*(q:ℝ)+(m:ℝ) := by exact_mod_cast X
      push_cast
      linarith
    · apply (div_le_iff₀ hmr).2
      have Y' : 2*(q:ℝ)+(m:ℝ) ≤ 2*(-((m:ℝ)*(k:ℝ))) := by exact_mod_cast Y
      push_cast
      linarith
#print axioms solution
end LeanMathProofs.Range1301_1350.N1336

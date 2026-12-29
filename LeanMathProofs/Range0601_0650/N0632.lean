import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic
namespace LeanMathProofs.Range0601_0650.N0632
open Finset
set_option maxHeartbeats 3000000 in
/-- Convert the strict nested-radical inequalities to an exact integer interval. -/
theorem criterion (n c : ℕ) (hn : 0<n) (hc : 0<c) :
    (n:ℝ)<Real.sqrt ((c:ℝ)+Real.sqrt c) ∧
      Real.sqrt ((c:ℝ)+Real.sqrt c)<(n:ℝ)+1 ↔
    n*n-n+1≤c ∧ c≤n*n+n := by
  have hnR : (0:ℝ)<n := by exact_mod_cast hn
  have hcR : (0:ℝ)<c := by exact_mod_cast hc
  let u := Real.sqrt (c:ℝ)
  let v := Real.sqrt ((c:ℝ)+u)
  have hu : 0≤u := Real.sqrt_nonneg _
  have hu2 : u^2=(c:ℝ) := Real.sq_sqrt hcR.le
  have hv : 0≤v := Real.sqrt_nonneg _
  have hv2 : v^2=(c:ℝ)+u := Real.sq_sqrt (by linarith)
  change (n:ℝ)<v ∧ v<(n:ℝ)+1 ↔ _
  have hnn : n≤n*n := by
    simpa [one_mul] using Nat.mul_le_mul_right n (show 1≤n by omega)
  have hconv : ((n*n-n+1 : ℕ):ℝ)=(n:ℝ)^2-n+1 := by
    rw [Nat.cast_add,Nat.cast_sub hnn,Nat.cast_mul]
    ring
  constructor
  · rintro ⟨hl,hh⟩
    have hL : (n:ℝ)^2<(c:ℝ)+u := by nlinarith [mul_pos (sub_pos.mpr hl) (show 0<v+n by linarith)]
    have hU : (c:ℝ)+u<((n:ℝ)+1)^2 := by nlinarith [mul_pos (sub_pos.mpr hh) (show 0<v+n+1 by linarith)]
    constructor
    · by_contra! h
      have hnat : c≤n*n-n := by omega
      have h' : (c:ℝ)≤(n:ℝ)^2-n := by
        have ht : (c:ℝ)≤((n*n-n:ℕ):ℝ) := by exact_mod_cast hnat
        rw [Nat.cast_sub hnn,Nat.cast_mul] at ht
        nlinarith
      have hu' : u≤(n:ℝ) := by
        by_contra! hbad
        nlinarith [mul_pos (sub_pos.mpr hbad) (show 0<u+n by linarith)]
      linarith
    · by_contra! h
      have h' : (n:ℝ)^2+n+1≤c := by
        have ht : ((n*n+n+1:ℕ):ℝ)≤c := by exact_mod_cast (show n*n+n+1≤c by omega)
        push_cast at ht
        nlinarith
      have hu' : (n:ℝ)<u := by
        by_contra! hbad
        nlinarith [mul_nonneg (sub_nonneg.mpr hbad) (show 0≤u+n by linarith)]
      nlinarith
  · rintro ⟨hl,hh⟩
    have hL : (n:ℝ)^2-n+1≤c := by
      have ht : ((n*n-n+1:ℕ):ℝ)≤c := by exact_mod_cast hl
      linarith
    have hU : (c:ℝ)≤(n:ℝ)^2+n := by
      have ht : (c:ℝ)≤((n*n+n:ℕ):ℝ) := by exact_mod_cast hh
      push_cast at ht
      nlinarith
    have hu1 : (n:ℝ)-1<u := by
      by_contra! h
      have hnn' : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0≤u+n-1 by linarith)]
    have hu2' : u<(n:ℝ)+1 := by
      by_contra! h
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0≤u+n+1 by linarith)]
    constructor
    · by_contra! h
      nlinarith only [hv2,hL,hu1,mul_nonneg (sub_nonneg.mpr h) (show 0≤v+n by linarith)]
    · by_contra! h
      nlinarith only [hv2,hU,hu2',mul_nonneg (sub_nonneg.mpr h) (show 0≤v+n+1 by linarith)]
noncomputable def candidates (n : ℕ) : Finset ℕ := (Finset.Icc (n*n-n+1) (n*n+n))
theorem solution (n : ℕ) (hn : 0<n) :
    (∀ c, c∈candidates n ↔ 0<c ∧
       (n:ℝ)<Real.sqrt ((c:ℝ)+Real.sqrt c) ∧
       Real.sqrt ((c:ℝ)+Real.sqrt c)<(n:ℝ)+1) ∧
    (candidates n).card=2*n := by
  have hnn : n≤n*n := by simpa using Nat.mul_le_mul_right n (show 1≤n by omega)
  constructor
  · intro c
    simp [candidates]
    constructor
    · intro h
      have hc : 0<c := by omega
      exact ⟨hc,(criterion n c hn hc).mpr h⟩
    · rintro ⟨hc,h⟩
      exact (criterion n c hn hc).mp h
  · rw [candidates,Nat.card_Icc]
    omega
#print axioms solution
end LeanMathProofs.Range0601_0650.N0632

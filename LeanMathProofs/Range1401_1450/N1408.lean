import Mathlib
namespace LeanMathProofs.Range1401_1450.N1408
open Real
noncomputable def tau : ℝ := (1+Real.sqrt 5)/2
noncomputable def tau' : ℝ := (1-Real.sqrt 5)/2
theorem tau_eq : tau^2=tau+1 := by
  unfold tau
  nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (5:ℝ))]
theorem tau'_eq : tau'^2=tau'+1 := by
  unfold tau'
  nlinarith [Real.sq_sqrt (by norm_num : 0 ≤ (5:ℝ))]
theorem tau_irrational : Irrational tau := by
  have h := Nat.Prime.irrational_sqrt (show Nat.Prime 5 by norm_num)
  convert (h.ratCast_add 1).div_ratCast (by decide : (2:ℚ) ≠ 0) using 1; norm_num [tau,add_comm]
theorem fibonacci_matrix_eigenvectors (k l m n : ℤ) :
    (∃ lam : ℝ, (k:ℝ)*tau+l = lam*tau ∧ (m:ℝ)*tau+n = lam) ↔
    k=m+n ∧ l=m := by
  constructor
  · rintro ⟨lam,h1,h2⟩
    rw [← h2] at h1
    have he : ((k-m-n:ℤ):ℝ)*tau = (m-l:ℤ) := by
      push_cast
      linear_combination h1 + (m:ℝ)*tau_eq
    have hk : k-m-n=0 := by
      by_cases hn : k-m-n=0
      · exact hn
      · exfalso
        have hr : ((k-m-n:ℤ):ℝ) ≠ 0 := by exact_mod_cast hn
        have hrat : tau = (((m-l:ℤ):ℚ)/((k-m-n:ℤ):ℚ):ℚ) := by
          have hh : tau * (((k-m-n:ℤ):ℝ)) = ((m-l:ℤ):ℝ) := by
            rw [mul_comm]; exact he
          have hz : tau = ((m-l:ℤ):ℝ) / ((k-m-n:ℤ):ℝ) := (eq_div_iff hr).2 hh
          simpa only [Rat.cast_div,Rat.cast_intCast] using hz
        exact (tau_irrational.ne_rat _) hrat
    rw [hk,Int.cast_zero,zero_mul] at he
    have hm : m-l=0 := by exact_mod_cast he.symm
    omega
  · rintro ⟨hk,hl⟩
    rw [hk,hl]
    refine ⟨(m:ℝ)*tau+n,?_ ,rfl⟩
    push_cast
    linear_combination -(m:ℝ)*tau_eq
theorem fibonacci_conjugate_eigenvalue (m n : ℤ) :
    ((m+n:ℤ):ℝ)*tau' + m = ((m:ℝ)*tau'+n)*tau' := by
  push_cast
  linear_combination -(m:ℝ)*tau'_eq
theorem eigenvalues_exhaustive (m n : ℤ) (lam : ℝ) :
    (((m+n:ℤ):ℝ)-lam)*((n:ℝ)-lam)-(m:ℝ)^2 = 0 ↔
      lam=(n:ℝ)+(m:ℝ)*tau ∨ lam=(n:ℝ)+(m:ℝ)*tau' := by
  have hsum : tau+tau'=1 := by unfold tau tau'; ring
  have hprod : tau*tau' = -1 := by
    unfold tau tau'
    nlinarith [Real.sq_sqrt (by norm_num : 0≤(5:ℝ))]
  have he : (((m+n:ℤ):ℝ)-lam)*((n:ℝ)-lam)-(m:ℝ)^2 =
      (lam-((n:ℝ)+(m:ℝ)*tau))*(lam-((n:ℝ)+(m:ℝ)*tau')) := by
    push_cast
    linear_combination ((m:ℝ)*lam-(m:ℝ)*n)*hsum-(m:ℝ)^2*hprod
  rw [he,mul_eq_zero,sub_eq_zero,sub_eq_zero]
#print axioms eigenvalues_exhaustive
#print axioms tau_eq
#print axioms tau'_eq
#print axioms tau_irrational
#print axioms fibonacci_matrix_eigenvectors
#print axioms fibonacci_conjugate_eigenvalue
end LeanMathProofs.Range1401_1450.N1408

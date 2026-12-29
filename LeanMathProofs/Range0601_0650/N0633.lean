import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic
namespace LeanMathProofs.Range0601_0650.N0633
/-- The list of 100 distinct powers of two satisfies the prescribed trigonometric exclusion. -/
lemma sin_double_power (y : ℝ) (hy : Real.sin y=1) (k : ℕ) (hk : 0<k) :
    Real.sin ((2:ℝ)^k*y)=0 := by
  have hc : Real.cos y=0 := by
    have h := Real.sin_sq_add_cos_sq y
    rw [hy] at h
    nlinarith
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hk)
  induction m with
  | zero => simp [pow_succ,Real.sin_two_mul,hy,hc]
  | succ m ih =>
    rw [pow_succ,show (2:ℝ)^(m+1)*2*y=2*((2:ℝ)^(m+1)*y) by ring,Real.sin_two_mul,ih (by omega)]
    ring
theorem solution : ∃ n : Fin 100 → ℕ,
    (∀ i, 0<n i) ∧ Function.Injective n ∧
      ∀ i j : Fin 100, i<j → ∀ x : ℝ,
      Real.sin (x/(n i:ℝ))+Real.sin (x/(n j:ℝ)) ≠ 2 := by
  refine ⟨fun i => 2^i.val,by intro i; positivity,?_,?_⟩
  · intro i j h
    apply Fin.ext
    exact (pow_right_injective₀ (by decide : 0<(2:ℕ)) (by decide)) h
  · intro i j hij x h
    simp only [Nat.cast_pow,Nat.cast_ofNat] at h
    have h1 : Real.sin (x/(2:ℝ)^i.val)=1 := by linarith [Real.sin_le_one (x/(2:ℝ)^i.val),Real.sin_le_one (x/(2:ℝ)^j.val)]
    have h2 : Real.sin (x/(2:ℝ)^j.val)=1 := by linarith [Real.sin_le_one (x/(2:ℝ)^i.val),Real.sin_le_one (x/(2:ℝ)^j.val)]
    have hj : i.val+(j.val-i.val)=j.val := by omega
    have e : (2:ℝ)^(j.val-i.val)*(x/(2:ℝ)^j.val)=x/(2:ℝ)^i.val := by
      rw [←hj,pow_add]
      field_simp
      ring
    have hh := sin_double_power _ h2 (j.val-i.val) (by omega)
    rw [e,h1] at hh
    norm_num at hh
#print axioms solution
end LeanMathProofs.Range0601_0650.N0633

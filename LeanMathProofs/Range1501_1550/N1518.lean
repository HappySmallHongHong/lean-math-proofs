import Mathlib
namespace LeanMathProofs.Range1501_1550.N1518
open Polynomial
-- Treeby Lemma 2, p3: coefficientwise dilation relation, with polynomial
-- identity (equivalent to pointwise equality over infinite real field).
theorem dilation_monomial (T : ℝ[X]) (α c₀ : ℝ) (ha : 0<α)
    (ha1 : α≠1) (h : T.comp (C α * X) = C c₀ * T) :
    T=0 ∨ ∃ d : ℕ, ∃ c : ℝ, c≠0 ∧ T=monomial d c ∧ c₀=α^d := by
  classical
  by_cases ht : T=0
  · exact Or.inl ht
  · right
    have scale_coeff (P : ℝ[X]) (n : ℕ) : (P.comp (C α*X)).coeff n=P.coeff n*α^n := by
      induction P using Polynomial.induction_on' with
      | add P Q hp hq =>
        rw [add_comp,coeff_add,coeff_add,hp,hq,add_mul]
      | monomial j a =>
        rw [monomial_comp,mul_pow,← C_pow,← mul_assoc,← C_mul,coeff_C_mul_X_pow,coeff_monomial]
        by_cases hnj : n=j
        · subst n; simp
        · simp [hnj,Ne.symm hnj]
    -- use coefficient of comp C a * X
    have he (n : ℕ) : T.coeff n*α^n=c₀*T.coeff n := by
      have hh := congrArg (fun P : ℝ[X] => P.coeff n) h
      -- coefficient of scaled X substitution
      simpa [scale_coeff,Polynomial.coeff_C_mul] using hh
    let d := T.natDegree
    have hc : T.coeff d≠0 := by rw [Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr ht
    have hl : c₀=α^d := by
      have hh := he d
      exact (mul_left_cancel₀ hc (by simpa [mul_comm] using hh)).symm
    have hinj : Function.Injective (fun n : ℕ => α^n) := by
      by_cases h : 1<α
      · exact (pow_right_strictMono₀ h).injective
      · exact (pow_right_strictAnti₀ ha (lt_of_le_of_ne (le_of_not_gt h) ha1)).injective
    refine ⟨d,T.coeff d,hc,?_,hl⟩
    ext n
    by_cases hn : n=d
    · subst n; simp
    · have hn0 : T.coeff n=0 := by
        by_contra hne
        have hα : c₀=α^n := by
          have hh := he n
          rw [mul_comm c₀ (T.coeff n)] at hh
          exact (mul_left_cancel₀ hne hh).symm
        exact hn (hinj (hα.symm.trans hl))
      simp [Polynomial.coeff_monomial,hn,Ne.symm hn,hn0]
#print axioms dilation_monomial
end LeanMathProofs.Range1501_1550.N1518

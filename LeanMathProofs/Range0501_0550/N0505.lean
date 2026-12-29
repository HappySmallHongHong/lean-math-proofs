import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
/- Aljawi ,  Conde ,  Feki ,  DOI 10.3934/math.2025907 ,  Theorem 3.2 ,  pp.20299–20300. -/
namespace LeanMathProofs.Range0501_0550.N0505
open Real
open scoped ComplexInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
theorem solution (P : E→ₗ[ℂ] E) (hid : ∀ x , P (P x)=P x)
    (hself : ∀ x y ,  ⟪P x , y⟫=⟪x , P y⟫)
    (x y : E) (f : ℝ→ℝ) {α r : ℝ}
    (hα : α∈Set.Icc 0 1) (hf : ∀ t∈Set.Icc (0:ℝ) 1 , 0≤f t ∧ f t≤1 ∧ f t+f (1-t)=1)
    (hr : 0<r) :
    let A := ‖⟪P x , y⟫-⟪x , y⟫‖
    let B := ‖x-P x‖*‖y-P y‖
    let C := f (1-α)*‖x-P x‖^(r/2)*‖y-P y‖^(r/2)*‖⟪x-P x , y⟫‖^(r/2)+
      f α*‖x-P x‖^r*‖y-P y‖^r
    A^r≤C ∧ C≤B^r ∧ B^r≤(‖x‖*‖y‖-‖P x‖*‖P y‖)^r ∧
      (‖x‖*‖y‖-‖P x‖*‖P y‖)^r≤(‖x‖*‖y‖)^r := by
  dsimp
  let A := ‖⟪x-P x , y⟫‖
  let B := ‖x-P x‖*‖y-P y‖
  have hA : ‖⟪P x , y⟫-⟪x , y⟫‖=A := by unfold A; rw [inner_sub_left,norm_sub_rev]
  have hortho (a b : E) : ⟪a-P a , P b⟫=0 := by
    rw [inner_sub_left,← hself a b,← hself (P a) b,hid,sub_self]
  have hB : A≤B := by
    have h := @norm_inner_le_norm ℂ E _ _ _ (x-P x) (y-P y)
    rw [inner_sub_right , hortho , sub_zero] at h
    exact h
  have hN (a : E) : ‖a‖^2=‖a-P a‖^2+‖P a‖^2 := by
    have H := @norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero ℂ E _ _ _ (a-P a) (P a) (hortho a a)
    simpa only [pow_two,sub_add_cancel] using H
  have hPx : ‖P x‖≤‖x‖ := by nlinarith [hN x , norm_nonneg (P x) , norm_nonneg x , sq_nonneg ‖x-P x‖]
  have hPy : ‖P y‖≤‖y‖ := by nlinarith [hN y , norm_nonneg (P y) , norm_nonneg y , sq_nonneg ‖y-P y‖]
  have hD : 0≤‖x‖*‖y‖-‖P x‖*‖P y‖ := sub_nonneg.mpr (mul_le_mul hPx hPy (norm_nonneg _) (norm_nonneg _))
  have hBpos : 0≤B := by unfold B; positivity
  have hD' : B≤‖x‖*‖y‖-‖P x‖*‖P y‖ := by
    have HH : B^2=(‖x‖^2-‖P x‖^2)*(‖y‖^2-‖P y‖^2) := by unfold B; rw [mul_pow , hN x , hN y]; ring
    have H : B^2≤(‖x‖*‖y‖-‖P x‖*‖P y‖)^2 := by rw [HH]; nlinarith [sq_nonneg (‖x‖*‖P y‖-‖P x‖*‖y‖)]
    nlinarith
  have hA0 : 0≤A := norm_nonneg _
  have hP1 := rpow_le_rpow hA0 hB (show 0≤r/2 by positivity)
  have hP2 := rpow_le_rpow hA0 hB hr.le
  have hA2 : A^r=A^(r/2)*A^(r/2) := by
    rw [← rpow_add' hA0 (by linarith : r/2+r/2≠0)]; congr 1; ring
  have hB2 : B^r=B^(r/2)*B^(r/2) := by
    rw [← rpow_add' hBpos (by linarith : r/2+r/2≠0)]; congr 1; ring
  have h1 : 0≤f α := (hf α hα).1
  have h2 : 0≤f (1-α) := (hf _ ⟨by linarith [hα.2] , by linarith [hα.1]⟩).1
  have hsum := (hf α hα).2.2
  have Hleft := mul_le_mul_of_nonneg_right hP1 (rpow_nonneg hA0 (r/2))
  have Hright := mul_le_mul_of_nonneg_left hP1 (rpow_nonneg hBpos (r/2))
  rw [← hA2] at Hleft
  rw [← hB2] at Hright
  have L1 := mul_le_mul_of_nonneg_left Hleft h2
  have L2 := mul_le_mul_of_nonneg_left hP2 h1
  have R1 := mul_le_mul_of_nonneg_left Hright h2
  have L : A^r≤f (1-α)*B^(r/2)*A^(r/2)+f α*B^r := by nlinarith [congrArg (fun z : ℝ=>z*A^r) hsum]
  have R : f (1-α)*B^(r/2)*A^(r/2)+f α*B^r≤B^r := by nlinarith [congrArg (fun z : ℝ=>z*B^r) hsum]
  rw [hA]
  have HB (s : ℝ) : B^s=‖x-P x‖^s*‖y-P y‖^s := mul_rpow (norm_nonneg _) (norm_nonneg _)
  rw [HB] at L R
  rw [HB] at L R
  exact ⟨by simpa [mul_assoc , A] using L , by simpa [mul_assoc , A,mul_rpow (norm_nonneg (x-P x)) (norm_nonneg (y-P y))] using R , 
    rpow_le_rpow hBpos hD' hr.le ,  rpow_le_rpow hD (by linarith [mul_nonneg (norm_nonneg (P x)) (norm_nonneg (P y))]) hr.le⟩
#print axioms solution
end LeanMathProofs.Range0501_0550.N0505

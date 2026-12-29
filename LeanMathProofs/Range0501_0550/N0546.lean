import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic
/- Horváth (2015 ,  2018) ,  reproduced as Theorem 1.1 in
   An elementary proof of Walker's refined Cauchy–Schwarz inequality (2026).
   Primary source original citation recorded in manifest. -/
namespace LeanMathProofs.Range0501_0550.N0546
open Real
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
private theorem unit {u v w : E} (hu : ‖u‖=1) (hv : ‖v‖=1) (hw : ‖w‖=1) :
    let a := ⟪u , v⟫_ℝ 
    let b := ⟪u , w⟫_ℝ 
    let c := ⟪w , v⟫_ℝ 
    (a-b*c)^2≤(1-b^2)*(1-c^2) ∧
      |b*c|-sqrt ((1-b^2)*(1-c^2))≤|a| ∧
      |a|≤|b*c|+sqrt ((1-b^2)*(1-c^2)) := by
  dsimp
  let a := ⟪u , v⟫_ℝ 
  let b := ⟪u , w⟫_ℝ 
  let c := ⟪w , v⟫_ℝ 
  let U := u-b•w
  let V := v-c•w
  have hww : ⟪w , w⟫_ℝ =1 := by rw [real_inner_self_eq_norm_sq , hw]; norm_num
  have hU : ‖U‖^2=1-b^2 := by
    unfold U
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left , inner_sub_right , real_inner_smul_left , real_inner_smul_right , 
      real_inner_self_eq_norm_sq , hu , hw , one_pow , one_mul , mul_one]
    have h : ⟪w , u⟫_ℝ =b := real_inner_comm _ _
    rw [h,norm_smul,Real.norm_eq_abs,hw,mul_one,sq_abs]; change 1-b*b-(b*b-b^2)=1-b^2
    ring
  have hV : ‖V‖^2=1-c^2 := by
    unfold V
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left , inner_sub_right , real_inner_smul_left , real_inner_smul_right , 
      real_inner_self_eq_norm_sq , hv , hw , one_pow , one_mul , mul_one]
    have h : ⟪v , w⟫_ℝ =c := real_inner_comm _ _
    rw [h,norm_smul,Real.norm_eq_abs,hw,mul_one,sq_abs]; change 1-c*c-(c*c-c^2)=1-c^2
    ring
  have hUV : ⟪U , V⟫_ℝ =a-b*c := by
    unfold U V
    simp only [inner_sub_left , inner_sub_right , real_inner_smul_left , real_inner_smul_right , hww]
    change a-b*c-(c*b-c*(b*1))=a-b*c
    ring
  have hc := @norm_inner_le_norm ℝ E _ _ _ U V
  rw [Real.norm_eq_abs , hUV] at hc
  have hcs : (a-b*c)^2≤(1-b^2)*(1-c^2) := by
    have H := pow_le_pow_left₀ (abs_nonneg (a-b*c)) hc 2
    rw [sq_abs , mul_pow , hU , hV] at H
    exact H
  have hp : 0≤(1-b^2)*(1-c^2) := by rw [← hU , ← hV]; positivity
  have hr : |a-b*c|≤sqrt ((1-b^2)*(1-c^2)) := by
    have hs := sq_sqrt hp
    nlinarith [abs_nonneg (a-b*c) , sqrt_nonneg ((1-b^2)*(1-c^2)) , sq_abs (a-b*c)]
  have hA := abs_sub_abs_le_abs_sub a (b*c)
  have hB := abs_sub_abs_le_abs_sub (b*c) a
  rw [abs_sub_comm (b*c) a] at hB
  exact ⟨hcs , by linarith , by linarith⟩
theorem solution (u v w : E) (hu : u≠0) (hv : v≠0) (hw : w≠0) :
    let a := ⟪u , v⟫_ℝ /(‖u‖*‖v‖)
    let b := ⟪u , w⟫_ℝ /(‖u‖*‖w‖)
    let c := ⟪w , v⟫_ℝ /(‖w‖*‖v‖)
    (a-b*c)^2≤(1-b^2)*(1-c^2) ∧
      |b*c|-sqrt ((1-b^2)*(1-c^2))≤|a| ∧
      |a|≤|b*c|+sqrt ((1-b^2)*(1-c^2)) := by
  let U := ‖u‖⁻¹ • u
  let V := ‖v‖⁻¹ • v
  let W := ‖w‖⁻¹ • w
  have hU : ‖U‖=1 := by simp [U , norm_smul , Real.norm_eq_abs , abs_of_nonneg (inv_nonneg.mpr (norm_nonneg u)) , norm_ne_zero_iff.mpr hu]
  have hV : ‖V‖=1 := by simp [V , norm_smul , Real.norm_eq_abs , abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v)) , norm_ne_zero_iff.mpr hv]
  have hW : ‖W‖=1 := by simp [W , norm_smul , Real.norm_eq_abs , abs_of_nonneg (inv_nonneg.mpr (norm_nonneg w)) , norm_ne_zero_iff.mpr hw]
  have h1 : ⟪U , V⟫_ℝ =⟪u , v⟫_ℝ /(‖u‖*‖v‖) := by simp [U , V , real_inner_smul_left , real_inner_smul_right]; ring
  have h2 : ⟪U , W⟫_ℝ =⟪u , w⟫_ℝ /(‖u‖*‖w‖) := by simp [U , W , real_inner_smul_left , real_inner_smul_right]; ring
  have h3 : ⟪W , V⟫_ℝ =⟪w , v⟫_ℝ /(‖w‖*‖v‖) := by simp [W , V , real_inner_smul_left , real_inner_smul_right]; ring
  simpa only [h1 , h2 , h3] using unit hU hV hW
#print axioms solution
end LeanMathProofs.Range0501_0550.N0546

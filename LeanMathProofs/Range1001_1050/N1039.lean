import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.NormedSpace.OperatorNorm.Basic
import Mathlib.Tactic
open scoped ComplexInnerProductSpace
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
/- Xiang–Lin–Chen–Xu, JMI 20 (2026), Theorem 6 pp.86–87.
 doi:10.7153/jmi-2026-20-06. Operator form using W_sigma and W_sigma^c
 induced by an alternate dual frame. Their sum is identity; general
 complementary bounded linear operators satisfy the same exact estimate. -/
namespace LeanMathProofs.Range1001_1050.N1039

private theorem bounds (W V:E→L[ℂ]E) (hWV:∀ x,W x+V x=x) (x:E):
    ‖W x‖^2≤‖W‖^2*‖x‖^2 ∧ ‖V x‖^2≤‖V‖^2*‖x‖^2 ∧
    Complex.re ⟪V x,x⟫≤‖V‖*‖x‖^2 ∧
    ‖W x‖^2=‖x‖^2-2*Complex.re ⟪x,V x⟫+‖V x‖^2 ∧
    Complex.re ⟪W x,x⟫+Complex.re ⟪V x,x⟫=‖x‖^2 := by
  have HW:=W.le_opNorm x
  have HV:=V.le_opNorm x
  have HS (A:E→L[ℂ]E) (H:‖A x‖≤‖A‖*‖x‖):‖A x‖^2≤‖A‖^2*‖x‖^2:=by
    have HH:=mul_le_mul H H (norm_nonneg _) (by positivity)
    nlinarith only [HH]
  have HI:Complex.re ⟪V x,x⟫≤‖V x‖*‖x‖:=@re_inner_le_norm ℂ E _ _ _ (V x) x
  have HM:=mul_le_mul_of_nonneg_right HV (norm_nonneg x)
  have HE:x-V x=W x:=by exact sub_eq_iff_eq_add.mpr (hWV x).symm
  have Hsub:‖x-V x‖^2=‖x‖^2-2*Complex.re ⟪x,V x⟫+‖V x‖^2:=@norm_sub_sq ℂ E _ _ _ x (V x)
  rw [HE] at Hsub
  have Hamb:=congrArg Complex.re (show ⟪W x,x⟫+⟪V x,x⟫=⟪x,x⟫ by rw [←inner_add_left,hWV])
  have Hself:Complex.re ⟪x,x⟫=‖x‖^2:=@inner_self_eq_norm_sq ℂ E _ _ _ x
  rw [Complex.add_re,Hself] at Hamb
  exact ⟨HS W HW,HS V HV,by nlinarith only [HI,HM],Hsub,Hamb⟩
theorem solution (W V : E→L[ℂ]E) (hWV:∀ x,W x+V x=x)
    (x:E) (t:ℝ) (ht:t∈Set.Icc (0:ℝ) 2) :
    (1-t-(2-t)*‖V‖)*‖x‖^2 ≤ ‖W x‖^2-t*Complex.re ⟪W x,x⟫ ∧
    ‖W x‖^2-t*Complex.re ⟪W x,x⟫ ≤
      ((2-t)*‖W‖^2+t*(‖V‖^2-1))/2*‖x‖^2 := by
  obtain ⟨Hw,Hv,Hi,Hsub,Hadd⟩:=bounds W V hWV x
  have Hsym:Complex.re ⟪x,V x⟫=Complex.re ⟪V x,x⟫:=by
    exact @inner_re_symm ℂ E _ _ _ x (V x)
  rw [Hsym] at Hsub
  have H1:=mul_le_mul_of_nonneg_left Hi (show 0≤2-t by linarith [ht.2])
  have H2:=mul_le_mul_of_nonneg_left Hw (show 0≤2-t by linarith [ht.2])
  have H3:=mul_le_mul_of_nonneg_left Hv ht.1
  have HA:=congrArg (fun z:ℝ=>t*z) Hsub
  have HB:=congrArg (fun z:ℝ=>t*z) Hadd
  dsimp at HA HB
  constructor
  · nlinarith only [Hsub,H1,HB,sq_nonneg ‖V x‖]
  · nlinarith only [H2,H3,HA,HB]
#print axioms solution
end LeanMathProofs.Range1001_1050.N1039

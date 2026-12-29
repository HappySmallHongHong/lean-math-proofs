import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic
/- Xiang–Lin–Chen–Xu, JMI20 (2026), Theorem 8 p88, Eq (17)–(18).
 doi:10.7153/jmi-2026-20-06. Exact projection form (18), without
 normalization, where P is the coordinate projection and Q is the
 orthogonal projection onto the range of the frame analysis operator. -/
namespace LeanMathProofs.Range1001_1050.N1041
open scoped ComplexInnerProductSpace
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
private theorem ortho (P:E→ₗ[ℂ]E) (hid:∀ v,P (P v)=P v)
    (hself:∀ v w,⟪P v,w⟫=⟪v,P w⟫) (v w:E) :
    ⟪v-P v,P w⟫=0 := by rw [inner_sub_left,←hself v w,←hself (P v) w,hid,sub_self]
private theorem pyth (P:E→ₗ[ℂ]E) (hid:∀ v,P (P v)=P v)
    (hself:∀ v w,⟪P v,w⟫=⟪v,P w⟫) (v:E) :
    ‖v‖^2=‖v-P v‖^2+‖P v‖^2 := by
  have H:=@norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero ℂ E _ _ _ (v-P v) (P v) (ortho P hid hself v v)
  simpa only [pow_two,sub_add_cancel] using H
theorem solution (P Q:E→ₗ[ℂ]E) (hP:∀ v,P (P v)=P v) (hQ:∀ v,Q (Q v)=Q v)
    (hsP:∀ v w,⟪P v,w⟫=⟪v,P w⟫) (hsQ:∀ v w,⟪Q v,w⟫=⟪v,Q w⟫)
    (y:E) (hy:Q y=y) (t:ℝ) :
    ‖y-P y‖^2-2*‖P y‖^2 ≤ ‖Q (y-P y)‖^2-2*‖Q (P y)‖^2 ∧
    ‖Q (y-P y)‖^2-2*‖Q (P y)‖^2 ≤
      (1+t^2)*‖y-P y‖^2+(t^2-2*t-1)*‖P y‖^2 := by
  have HP:=pyth P hP hsP y
  have HQ:=pyth Q hQ hsQ (P y)
  have HE:⟪Q (P y),y⟫=⟪P y,P y⟫:=by
    rw [hsQ,hy,←hsP (P y) y,hP]
  have Hr:RCLike.re ⟪y,Q (P y)⟫=‖P y‖^2:=by
    rw [@inner_re_symm ℂ E _ _ _ y (Q (P y)),HE,inner_self_eq_norm_sq]
  have HS:=@norm_sub_sq ℂ E _ _ _ y (Q (P y))
  rw [Hr] at HS
  rw [map_sub,hy]
  have Ht:=@norm_sub_sq ℂ E _ _ _ ((t:ℂ) • y) (Q (P y))
  have Hinner : RCLike.re ⟪(t:ℂ) • y,Q (P y)⟫=t*‖P y‖^2:=by
    rw [inner_smul_left]
    change ((star (t:ℂ))*⟪y,Q (P y)⟫).re=t*‖P y‖^2
    simp [Complex.mul_re,show (⟪y,Q (P y)⟫:ℂ).re=‖P y‖^2 from Hr]
  rw [Hinner,norm_smul] at Ht
  simp only [Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs] at Ht
  have Hmul := congrArg (fun z:ℝ=>t^2*z) HP
  dsimp at Hmul
  constructor
  · nlinarith only [HP,HQ,HS,sq_nonneg ‖P y-Q (P y)‖]
  · nlinarith only [HP,HS,Ht,Hmul,sq_nonneg ‖(t:ℂ) • y-Q (P y)‖]
#print axioms solution
end LeanMathProofs.Range1001_1050.N1041

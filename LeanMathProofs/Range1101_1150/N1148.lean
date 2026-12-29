import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic
/- Moradi–Aldabbas–Sababheh, JMI20 (2026), Lemma6 p963,
 DOI 10.7153/jmi-2026-20-56. Exact scalar extremum for rhombic radius. -/
namespace LeanMathProofs.Range1101_1150.N1148
open Complex Set
def values (a b:ℂ):Set ℝ:={r|∃ α β:ℝ,α^2+β^2=1∧r=‖(α:ℂ)*(a+b)+(β:ℂ)*((a-b)/I)‖}
private theorem divI (z:ℂ):z/I=z*(-I):=by
  apply (div_eq_iff Complex.I_ne_zero).mpr
  have H:I*I=-1:=Complex.I_mul_I
  linear_combination z*H
private theorem expand (a b:ℂ) (α β:ℝ):
    (α:ℂ)*(a+b)+(β:ℂ)*((a-b)/I)=((α:ℂ)-(β:ℂ)*I)*a+((α:ℂ)+(β:ℂ)*I)*b:=by rw [divI];ring
private theorem norm_pm (α β:ℝ) (h:α^2+β^2=1):‖(α:ℂ)+(β:ℂ)*I‖=1:=by
  have H:‖(α:ℂ)+(β:ℂ)*I‖^2=1:=by rw [Complex.sq_norm,Complex.normSq_apply];simp; nlinarith
  nlinarith [norm_nonneg ((α:ℂ)+(β:ℂ)*I)]
theorem solution (a b:ℂ):IsGreatest (values a b) (‖a‖+‖b‖):=by
  constructor
  · let θ:ℝ:=(arg b-arg a)/2
    let α:=Real.cos θ
    let β:=-Real.sin θ
    have h:α^2+β^2=1:=by dsimp [α,β];nlinarith [Real.sin_sq_add_cos_sq θ]
    refine ⟨α,β,h,?_⟩
    rw [expand]
    have E1:(α:ℂ)-(β:ℂ)*I=exp ((θ:ℂ)*I):=by
      dsimp [α,β]
      rw [exp_mul_I]
      simp [Complex.ofReal_cos,Complex.ofReal_sin]
    have E2:(α:ℂ)+(β:ℂ)*I=exp (-(θ:ℂ)*I):=by
      dsimp [α,β]
      rw [exp_mul_I,Complex.cos_neg,Complex.sin_neg]
      simp [Complex.ofReal_cos,Complex.ofReal_sin]
    rw [E1,E2]
    have P:exp ((θ:ℂ)*I)*a=(‖a‖:ℂ)*exp ((((arg a+arg b)/2:ℝ):ℂ)*I):=calc
      _=exp ((θ:ℂ)*I)*((‖a‖:ℂ)*exp ((arg a:ℂ)*I)):=by rw [norm_mul_exp_arg_mul_I]
      _=(‖a‖:ℂ)*exp ((θ:ℂ)*I+(arg a:ℂ)*I):=by rw [exp_add];ring
      _=_:=by congr 2;dsimp [θ];push_cast;ring
    have Q:exp (-(θ:ℂ)*I)*b=(‖b‖:ℂ)*exp ((((arg a+arg b)/2:ℝ):ℂ)*I):=calc
      _=exp (-(θ:ℂ)*I)*((‖b‖:ℂ)*exp ((arg b:ℂ)*I)):=by rw [norm_mul_exp_arg_mul_I]
      _=(‖b‖:ℂ)*exp (-(θ:ℂ)*I+(arg b:ℂ)*I):=by rw [exp_add];ring
      _=_:=by congr 2;dsimp [θ];push_cast;ring
    rw [P,Q,←add_mul,norm_mul,norm_exp_ofReal_mul_I,mul_one,←ofReal_add,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  · rintro r ⟨α,β,h,rfl⟩
    rw [expand]
    have h1:‖(α:ℂ)-(β:ℂ)*I‖=1:=by simpa [sub_eq_add_neg] using norm_pm α (-β) (by simpa using h)
    have h2:=norm_pm α β h
    exact (norm_add_le _ _).trans (by rw [norm_mul,norm_mul,h1,h2,one_mul,one_mul])
#print axioms solution
end LeanMathProofs.Range1101_1150.N1148

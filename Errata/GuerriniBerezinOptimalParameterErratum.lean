import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
/- Guerrini–Madhusudanan–Kumar, JMI20 (2026), Theorem5.3 Eq(7)
 p1026, DOI 10.7153/jmi-2026-20-60. Correct affine minimization and
 scalar identity operator with admissible continuous factor functions. -/
namespace GuerriniBerezinOptimalParameterErratum
open Set Real
noncomputable def bound (M N R κ:ℝ):ℝ:=κ/2*M+(1-κ)/2*R*N
noncomputable def printed (M N R:ℝ):ℝ:=R*N/(M+R*N)
theorem corrected_endpoints (M N R κ:ℝ) (hκ:κ∈Icc (0:ℝ) 1):
    (∀ t∈Icc (0:ℝ) 1,bound M N R κ≤bound M N R t) ↔
    (R*N<M∧κ=0)∨(M<R*N∧κ=1)∨M=R*N :=by
  constructor
  · intro H
    rcases lt_trichotomy (R*N) M with h|h|h
    · left
      refine ⟨h,?_⟩
      by_contra! ne
      have hK:0<κ:=lt_of_le_of_ne hκ.1 (Ne.symm ne)
      have P:=mul_pos (sub_pos.mpr h) hK
      have Q:=H 0 (by norm_num)
      unfold bound at Q
      nlinarith only [P,Q]
    · exact Or.inr (Or.inr h.symm)
    · right;left
      refine ⟨h,?_⟩
      by_contra! ne
      have hK:0<1-κ:=sub_pos.mpr (lt_of_le_of_ne hκ.2 ne)
      have P:=mul_pos (sub_pos.mpr h) hK
      have Q:=H 1 (by norm_num)
      unfold bound at Q
      nlinarith only [P,Q]
  · intro H t ht
    rcases H with ⟨h,rfl⟩|⟨h,rfl⟩|h
    · have P:=mul_nonneg (sub_nonneg.mpr h.le) ht.1
      unfold bound
      nlinarith only [P]
    · have P:=mul_nonneg (sub_nonneg.mpr h.le) (sub_nonneg.mpr ht.2)
      unfold bound
      nlinarith only [P]
    · unfold bound
      rw [h]
      ring_nf
      rfl
noncomputable def f1 (x:ℝ):ℝ:=2*sqrt x
noncomputable def f2 (x:ℝ):ℝ:=sqrt x/2
theorem admissible : Continuous f1 ∧ Continuous f2 ∧
    (∀ x≥0,0≤f1 x∧0≤f2 x∧f1 x*f2 x=x) :=by
  refine ⟨by unfold f1;fun_prop,by unfold f2;fun_prop,?_⟩
  intro x hx
  unfold f1 f2
  refine ⟨by positivity,by positivity,?_⟩
  nlinarith [sq_sqrt hx]
noncomputable def M1:ℝ:=f1 1^4+f2 1^4
noncomputable def M2:ℝ:=f1 1^2+f2 1^2
theorem published_counterexample :
    M1=257/16∧M2=17/4∧printed M1 M2 1=68/325∧
    printed M1 M2 1∈Icc (0:ℝ) 1∧
    bound M1 M2 1 0<bound M1 M2 1 (printed M1 M2 1) :=by
  norm_num [M1,M2,f1,f2,printed,bound,Set.mem_Icc]
#print axioms corrected_endpoints
#print axioms admissible
#print axioms published_counterexample
end GuerriniBerezinOptimalParameterErratum

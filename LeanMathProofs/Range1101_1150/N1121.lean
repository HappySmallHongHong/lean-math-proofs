import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
/- Dragomir–Garayev, JMI20(2026), Thm1 Eq(2.1) pp890–891
 DOI 10.7153/jmi-2026-20-53. Exact first weighted Euclidean
 numerical radius estimate, generalized to any nonempty family of
 complex evaluations (the unit-sphere inner products in the source).
 W is the squared Euclidean radius, expressed as LUB of squared values. -/
namespace LeanMathProofs.Range1101_1150.N1121
open Real Set
private theorem reverse_left (a b t:ℝ) (ha:0<a) (hb:0<b) (ht1:t≤1/2):
    2*(1-t)*a*b≤a^(2*(1-t))*b^(2*t)+(1-2*t)*b^2:=by
  let f:=fun u:ℝ=>exp (2*(1-u)*log a+2*u*log b)
  have F:ConvexOn ℝ univ f:=by
    refine ⟨convex_univ,?_⟩
    intro x hx y hy c d hc hd hcd
    have H:=convexOn_exp.2 (mem_univ (2*(1-x)*log a+2*x*log b)) (mem_univ (2*(1-y)*log a+2*y*log b)) hc hd hcd
    simp only [smul_eq_mul] at H ⊢
    dsimp [f]
    rw [show c*(2*(1-x)*log a+2*x*log b)+d*(2*(1-y)*log a+2*y*log b)=
      2*(1-(c*x+d*y))*log a+2*(c*x+d*y)*log b by linear_combination (2*log a)*hcd] at H
    exact H
  let r:ℝ:=1/(2*(1-t))
  have hd:0<2*(1-t):=by linarith
  have hr:0≤r:=by dsimp [r];positivity
  have hr1:r≤1:=(div_le_one hd).mpr (by linarith)
  have H:=F.2 (mem_univ t) (mem_univ (1:ℝ)) hr (sub_nonneg.mpr hr1) (by ring:r+(1-r)=1)
  simp only [smul_eq_mul,mul_one] at H
  rw [show r*t+(1-r)=1/2 by dsimp [r];field_simp;ring] at H
  have E (u:ℝ):f u=a^(2*(1-u))*b^(2*u):=by
    dsimp [f]
    rw [exp_add,rpow_def_of_pos ha,rpow_def_of_pos hb]
    congr 1 <;> congr 1 <;> ring
  rw [E,E,E] at H
  norm_num at H
  have K:=mul_le_mul_of_nonneg_left H hd.le
  have E1:2*(1-t)*r=1:=by dsimp [r];field_simp
  have E2:2*(1-t)*(1-r)=1-2*t:=by nlinarith only [E1]
  nlinarith only [K,E1,E2,show 2*(1-t)*r*a^(2*(1-t))*b^(2*t)=a^(2*(1-t))*b^(2*t) by rw [E1,one_mul],
    show 2*(1-t)*(1-r)*b^2=(1-2*t)*b^2 by rw [E2]]
private theorem scalar (a b t:ℝ) (ha:0≤a) (hb:0≤b):
    (1-t)*a^2+t*b^2≤max t (1-t)*(a-b)^2+a^(2*(1-t))*b^(2*t):=by
  by_cases hA:a=0
  · subst a
    have H:=mul_le_mul_of_nonneg_right (le_max_left t (1-t)) (sq_nonneg b)
    nlinarith [rpow_nonneg (show 0≤(0:ℝ) by norm_num) (2*(1-t)),mul_nonneg (rpow_nonneg (show 0≤(0:ℝ) by norm_num) (2*(1-t))) (rpow_nonneg hb (2*t))]
  by_cases hB:b=0
  · subst b
    have H:=mul_le_mul_of_nonneg_right (le_max_right t (1-t)) (sq_nonneg a)
    nlinarith [mul_nonneg (rpow_nonneg ha (2*(1-t))) (rpow_nonneg (show 0≤(0:ℝ) by norm_num) (2*t))]
  have aP:0<a:=lt_of_le_of_ne ha (Ne.symm hA)
  have bP:0<b:=lt_of_le_of_ne hb (Ne.symm hB)
  by_cases h:t≤1/2
  · rw [max_eq_right (by linarith)]
    nlinarith only [reverse_left a b t aP bP h]
  · rw [max_eq_left (by linarith)]
    have H:=reverse_left b a (1-t) bP aP (by linarith)
    rw [show 1-(1-t)=t by ring] at H
    nlinarith only [H]
theorem solution {ι:Type*} [Nonempty ι] (A B:ι→ℂ) (t WA WB WD W:ℝ) (ht:t∈Icc (0:ℝ) 1)
    (hA:IsLUB (range fun i=>‖A i‖) WA) (hB:IsLUB (range fun i=>‖B i‖) WB)
    (hD:IsLUB (range fun i=>‖A i-B i‖) WD)
    (hW:IsLUB (range fun i=>(1-t)*‖A i‖^2+t*‖B i‖^2) W):
    W≤max t (1-t)*WD^2+WA^(2*(1-t))*WB^(2*t):=by
  obtain ⟨i⟩:=‹Nonempty ι›
  have A0:0≤WA:=(norm_nonneg (A i)).trans (hA.1 ⟨i,rfl⟩)
  have B0:0≤WB:=(norm_nonneg (B i)).trans (hB.1 ⟨i,rfl⟩)
  have D0:0≤WD:=(norm_nonneg (A i-B i)).trans (hD.1 ⟨i,rfl⟩)
  apply hW.2
  rintro r ⟨j,rfl⟩
  have D:|‖A j‖-‖B j‖|≤WD:=(abs_norm_sub_norm_le _ _).trans (hD.1 ⟨j,rfl⟩)
  have D':(‖A j‖-‖B j‖)^2≤WD^2:=by nlinarith [sq_abs (‖A j‖-‖B j‖),mul_nonneg (sub_nonneg.mpr D) (add_nonneg (abs_nonneg (‖A j‖-‖B j‖)) D0)]
  have AP:=rpow_le_rpow (norm_nonneg (A j)) (hA.1 ⟨j,rfl⟩) (by linarith [ht.2]:0≤2*(1-t))
  have BP:=rpow_le_rpow (norm_nonneg (B j)) (hB.1 ⟨j,rfl⟩) (by linarith [ht.1]:0≤2*t)
  exact (scalar _ _ t (norm_nonneg _) (norm_nonneg _)).trans
    (add_le_add (mul_le_mul_of_nonneg_left D' (ht.1.trans (le_max_left _ _)))
       (mul_le_mul AP BP (rpow_nonneg (norm_nonneg _) _) (rpow_nonneg A0 _)))
#print axioms solution
end LeanMathProofs.Range1101_1150.N1121

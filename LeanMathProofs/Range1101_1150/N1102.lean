import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
/- Yang–Yang, MIA27 (2024), Lemma 2.1 pp573–574 Eq(2.1).
 DOI 10.7153/mia-2024-27-39. Upper estimate for the generalized LYJ
 ratio from two unit-sphere bounds. No completeness needed. -/
namespace LeanMathProofs.Range1101_1150.N1102
open Real Set
variable {X:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
def ratios (l m:ℝ):Set ℝ := {r|∃ x y:X, (x≠0∨y≠0)∧
  r=(‖l • x+m • y‖^2+‖m • x-l • y‖^2)/((l^2+m^2)*(‖x‖^2+‖y‖^2))}
private theorem quad (A B t:ℝ) :
    A*t^2+2*B*t≤(A+sqrt (A^2+4*B^2))/2*(1+t^2):=by
  let S:=sqrt (A^2+4*B^2)
  let K:=(A+S)/2
  have hS0:0≤S:=sqrt_nonneg _
  have hs:S^2=A^2+4*B^2:=sq_sqrt (by positivity)
  have hsA:|A|≤S:=by
    have H:|A|^2= A^2:=sq_abs A
    nlinarith only [H,sq_nonneg B,abs_nonneg A,hS0,hs]
  have hk:0≤K:=by dsimp [K]; linarith [neg_abs_le A]
  have hka:0≤K-A:=by dsimp [K];linarith [le_abs_self A]
  have hprod:(K-A)*K=B^2:=by dsimp [K];nlinarith only [hs]
  change A*t^2+2*B*t≤K*(1+t^2)
  by_cases h:K-A=0
  · have hb:B=0:=by rw [h,zero_mul] at hprod; nlinarith
    have he:(K-A)*t^2=0:=by rw [h,zero_mul]
    have hb' : B*t=0:=by rw [hb,zero_mul]
    nlinarith only [hk,he,hb']
  · have hp:0<K-A:=lt_of_le_of_ne hka (Ne.symm h)
    have H:0≤(K-A)*((K-A)*t^2-2*B*t+K):=by
      nlinarith only [hprod,sq_nonneg ((K-A)*t-B)]
    have H':0≤(K-A)*t^2-2*B*t+K:=nonneg_of_mul_nonneg_right H hp
    linarith
private theorem sphere_bound (l m E F:ℝ) (hl:0<l) (hm:0<m)
    (hE:∀ x y:X,‖x‖=1→‖y‖=1→‖l • x+m • y‖^2+‖m • x-l • y‖^2≤E)
    (hF:∀ x y:X,‖x‖=1→‖y‖=1→l*‖l • x+m • y‖+m*‖m • x-l • y‖≤F)
    (x y:X) (hx:‖x‖=1) (hy:‖y‖=1) (t:ℝ) (ht:t∈Icc (0:ℝ) 1):
    (‖l • x+m • (t • y)‖^2+‖m • x-l • (t • y)‖^2)/((l^2+m^2)*(1+t^2))≤
    1+(E-2*F+sqrt ((E-2*F)^2+4*(F-l^2-m^2)^2))/(2*(l^2+m^2)) := by
  have ht':0≤1-t:=sub_nonneg.mpr ht.2
  have H1:=norm_add_le (t • (l • x+m • y)) ((1-t) • (l • x))
  have H2:=norm_add_le (t • (m • x-l • y)) ((1-t) • (m • x))
  rw [show t • (l • x+m • y)+(1-t) • (l • x)=l • x+m • (t • y) by module] at H1
  rw [show t • (m • x-l • y)+(1-t) • (m • x)=m • x-l • (t • y) by module] at H2
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1,abs_of_nonneg ht',abs_of_nonneg hl.le,abs_of_nonneg hm.le,hx,mul_one] at H1 H2
  have HS1:=mul_le_mul H1 H1 (norm_nonneg _) (add_nonneg (mul_nonneg ht.1 (norm_nonneg _)) (mul_nonneg ht' hl.le))
  have HS2:=mul_le_mul H2 H2 (norm_nonneg _) (add_nonneg (mul_nonneg ht.1 (norm_nonneg _)) (mul_nonneg ht' hm.le))
  have HE:=mul_le_mul_of_nonneg_left (hE x y hx hy) (sq_nonneg t)
  have HF:=mul_le_mul_of_nonneg_left (hF x y hx hy) (mul_nonneg (mul_nonneg (by norm_num:0≤(2:ℝ)) ht.1) ht')
  have Hmain:‖l • x+m • (t • y)‖^2+‖m • x-l • (t • y)‖^2≤
    E*t^2+2*t*(1-t)*F+(1-t)^2*(l^2+m^2):=by nlinarith only [HS1,HS2,HE,HF]
  have C:0<l^2+m^2:=by positivity
  have CD:0<(l^2+m^2)*(1+t^2):=by positivity
  apply (div_le_iff₀ CD).mpr
  have Q:=quad (E-2*F) (F-l^2-m^2) t
  have EQ:(1+(E-2*F+sqrt ((E-2*F)^2+4*(F-l^2-m^2)^2))/(2*(l^2+m^2)))*
      ((l^2+m^2)*(1+t^2))=(l^2+m^2)*(1+t^2)+(E-2*F+sqrt ((E-2*F)^2+4*(F-l^2-m^2)^2))/2*(1+t^2):=by field_simp;ring
  rw [EQ]
  nlinarith only [Hmain,Q]
private theorem arbitrary_ordered (l m E F:ℝ) (hl:0<l) (hm:0<m)
    (hE:∀ x y:X,‖x‖=1→‖y‖=1→‖l • x+m • y‖^2+‖m • x-l • y‖^2≤E)
    (hF:∀ x y:X,‖x‖=1→‖y‖=1→l*‖l • x+m • y‖+m*‖m • x-l • y‖≤F)
    (x y:X) (hx:x≠0) (hxy:‖y‖≤‖x‖):
    (‖l • x+m • y‖^2+‖m • x-l • y‖^2)/((l^2+m^2)*(‖x‖^2+‖y‖^2))≤
    1+(E-2*F+sqrt ((E-2*F)^2+4*(F-l^2-m^2)^2))/(2*(l^2+m^2)) := by
  classical
  have hx0:0<‖x‖:=norm_pos_iff.mpr hx
  let u:=(‖x‖)⁻¹ • x
  let t:=‖y‖/‖x‖
  have hu:‖u‖=1:=by dsimp [u];rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hx0.le),inv_mul_cancel₀ hx0.ne']
  have ht:t∈Icc (0:ℝ) 1:=⟨by positivity,(div_le_one hx0).mpr hxy⟩
  let v:=(if y=0 then u else (‖y‖)⁻¹ • y)
  have hv:‖v‖=1:=by
    dsimp [v]
    split_ifs with hy
    · exact hu
    · have hny:0<‖y‖:=norm_pos_iff.mpr hy
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hny.le),inv_mul_cancel₀ hny.ne']
  have He1:‖x‖ • u=x:=by dsimp [u];rw [smul_smul,mul_inv_cancel₀ hx0.ne',one_smul]
  have He2:‖x‖ • (t • v)=y:=by
    dsimp [t,v]
    split_ifs with hy
    · simp [hy]
    · have hny:0<‖y‖:=norm_pos_iff.mpr hy
      rw [smul_smul,smul_smul]
      have h:‖x‖*(‖y‖/‖x‖)*‖y‖⁻¹=1:=by field_simp
      rw [h,one_smul]
  have H:=sphere_bound l m E F hl hm hE hF u v hu hv t ht
  have EN:‖l • x+m • y‖=‖x‖*‖l • u+m • (t • v)‖:=by
    conv_lhs => rw [←He1,←He2]
    rw [show l • (‖x‖ • u)+m • (‖x‖ • (t • v))=‖x‖ • (l • u+m • (t • v)) by module,norm_smul,Real.norm_eq_abs,abs_of_nonneg hx0.le]
  have EM:‖m • x-l • y‖=‖x‖*‖m • u-l • (t • v)‖:=by
    conv_lhs => rw [←He1,←He2]
    rw [show m • (‖x‖ • u)-l • (‖x‖ • (t • v))=‖x‖ • (m • u-l • (t • v)) by module,norm_smul,Real.norm_eq_abs,abs_of_nonneg hx0.le]
  rw [EN,EM]
  convert H using 1
  dsimp [t]
  field_simp [show l^2+m^2≠0 by positivity,show 0<‖x‖^2+‖y‖^2 by positivity]
  ring
theorem solution (l m E F L:ℝ) (hl:0<l) (hm:0<m)
    (hE:∀ x y:X,‖x‖=1→‖y‖=1→‖l • x+m • y‖^2+‖m • x-l • y‖^2≤E)
    (hF:∀ x y:X,‖x‖=1→‖y‖=1→l*‖l • x+m • y‖+m*‖m • x-l • y‖≤F)
    (hL:IsLUB (ratios (X:=X) l m) L):
    L≤1+(E-2*F+sqrt ((E-2*F)^2+4*(F-l^2-m^2)^2))/(2*(l^2+m^2)) := by
  apply hL.2
  rintro r ⟨x,y,hxy,rfl⟩
  by_cases h:‖y‖≤‖x‖
  · have hx:x≠0:=by
      intro eq;subst x
      simp at h
      have hy:y=0:=h
      simp [hy] at hxy
    exact arbitrary_ordered l m E F hl hm hE hF x y hx h
  · have hy:y≠0:=by intro eq;subst y;simp [norm_nonneg] at h
    have h':‖-x‖≤‖y‖:=by simpa using le_of_not_ge h
    have H:=arbitrary_ordered l m E F hl hm hE hF y (-x) hy h'
    rw [show l • y+m • (-x)=-(m • x-l • y) by module, show m • y-l • (-x)=l • x+m • y by module,norm_neg,norm_neg] at H
    convert H using 1; ring
#print axioms solution
end LeanMathProofs.Range1101_1150.N1102

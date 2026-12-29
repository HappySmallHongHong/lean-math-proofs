import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic
/- Tang–Ji–Wang, MIA27 (2024), Theorem1 pp350–351.
 DOI 10.7153/mia-2024-27-25. Sharp upper bound and test-vector lower bound
 for C_{-∞}^{(p)}(a,X), including exact saturation at a≥2. -/
namespace LeanMathProofs.Range1051_1100.N1084
open Real Set
variable {X:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
noncomputable def denom (p:ℝ) (x y z:X):ℝ := (2:ℝ)^(p-2)*‖x‖^p+(2:ℝ)^(p-3)*(‖y‖^p+‖z‖^p)
noncomputable def ratio (p:ℝ) (x y z:X):ℝ := min (‖x+y‖^p) (‖x-z‖^p)/denom p x y z
def values (a p:ℝ):Set ℝ := {r|∃ x y z:X, (x≠0∨y≠0∨z≠0)∧‖y-z‖≤a*‖x‖∧r=ratio p x y z}
omit [NormedSpace ℝ X] in
private theorem positive (p:ℝ) (_hp:1≤p) (x y z:X) (h:x≠0∨y≠0∨z≠0):0<denom p x y z:=by
  unfold denom
  rcases h with h|h|h
  · have:=norm_pos_iff.mpr h; positivity
  · have:=norm_pos_iff.mpr h; positivity
  · have:=norm_pos_iff.mpr h; positivity
omit [NormedSpace ℝ X] in
private theorem pow_triangle (p:ℝ) (hp:1≤p) (x y:X):
    ‖x+y‖^p≤(2:ℝ)^(p-1)*(‖x‖^p+‖y‖^p):=by
  have H:= (convexOn_rpow hp).2 (show ‖x‖∈Ici (0:ℝ) from norm_nonneg _) (show ‖y‖∈Ici (0:ℝ) from norm_nonneg _)
      (show 0≤(1/2:ℝ) by norm_num) (show 0≤(1/2:ℝ) by norm_num) (by norm_num: (1/2:ℝ)+1/2=1)
  simp only [smul_eq_mul] at H
  have E:‖x‖+‖y‖=2*((1/2:ℝ)*‖x‖+(1/2:ℝ)*‖y‖):=by ring
  have H' := mul_le_mul_of_nonneg_left H (rpow_nonneg (by norm_num:0≤(2:ℝ)) p)
  have H1:=rpow_le_rpow (norm_nonneg (x+y)) (norm_add_le x y) (by linarith : 0≤p)
  rw [E,mul_rpow (by norm_num:0≤(2:ℝ)) (by positivity)] at H1
  have HP:(2:ℝ)^p=2*(2:ℝ)^(p-1):=by
    calc
      _=(2:ℝ)^(1+(p-1)):=by congr 1;ring
      _=_:=by rw [rpow_add (by norm_num:0<(2:ℝ)),rpow_one]
  rw [HP] at H1 H'
  nlinarith only [H1,H']
omit [NormedSpace ℝ X] in
private theorem upper (p:ℝ) (hp:1≤p) (x y z:X) (h:x≠0∨y≠0∨z≠0) : ratio p x y z≤2:=by
  have H1:=pow_triangle p hp x y
  have H2:=pow_triangle p hp x (-z)
  rw [←sub_eq_add_neg,norm_neg] at H2
  have M1:=min_le_left (‖x+y‖^p) (‖x-z‖^p)
  have M2:=min_le_right (‖x+y‖^p) (‖x-z‖^p)
  have HE:(2:ℝ)^(p-1)=2*(2:ℝ)^(p-2):=by
    calc
      _=(2:ℝ)^(1+(p-2)):=by congr 1;ring
      _=_:=by rw [rpow_add (by norm_num:0<(2:ℝ)),rpow_one]
  have HF:(2:ℝ)^(p-2)=2*(2:ℝ)^(p-3):=by
    calc
      _=(2:ℝ)^(1+(p-3)):=by congr 1;ring
      _=_:=by rw [rpow_add (by norm_num:0<(2:ℝ)),rpow_one]
  unfold ratio
  apply (div_le_iff₀ (positive p hp x y z h)).mpr
  unfold denom
  rw [HE] at H1 H2
  have H3:2*min (‖x+y‖^p) (‖x-z‖^p)≤2*(2:ℝ)^(p-2)*(‖x‖^p+‖y‖^p)+2*(2:ℝ)^(p-2)*(‖x‖^p+‖z‖^p):=by linarith
  rw [HF] at H3 ⊢
  nlinarith only [H3]
private theorem witness (p a:ℝ) (hp:1≤p) (ha:0≤a) (x:X) (hx:‖x‖=1):
    (a+2)^p/((2:ℝ)^(p-2)*((2:ℝ)^p+a^p))∈values (X:=X) a p := by
  let y:=(a/2) • x
  refine ⟨x,y,-y,Or.inl (by intro H;subst x;simp at hx),?_,?_⟩
  · have E:y- -y=a • x:=by dsimp [y];module
    rw [E,norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,hx,mul_one]
  · have E1:x+y=(1+a/2) • x:=by dsimp [y];module
    have nY:‖y‖=a/2:=by dsimp [y];rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),hx,mul_one]
    rw [ratio,sub_neg_eq_add,E1,min_self,denom,norm_neg,nY,hx,Real.one_rpow,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),hx,mul_one]
    have N:(1+a/2)^p=(a+2)^p/(2:ℝ)^p:=by rw [show 1+a/2=(a+2)/2 by ring,div_rpow (by positivity) (by norm_num)]
    rw [N,div_rpow ha (by norm_num:0≤(2:ℝ))]
    have Q:(2:ℝ)^(p-2)=2*(2:ℝ)^(p-3):=by
      calc
      _=(2:ℝ)^(1+(p-3)):=by congr 1;ring
      _=_:=by rw [rpow_add (by norm_num:0<(2:ℝ)),rpow_one]
    field_simp [show 0<(2:ℝ)^p by positivity,show 0<(2:ℝ)^(p-2) by positivity,
      show 0<(2:ℝ)^(p-3) by positivity,show 0<(2:ℝ)^p+a^p by positivity]
    rw [Q]
    ring
    simp
theorem solution (p a C:ℝ) (hp:1≤p) (ha:0≤a) (hunit:∃ x:X,‖x‖=1)
    (hC:IsLUB (values (X:=X) a p) C):
    (a+2)^p/((2:ℝ)^(p-2)*((2:ℝ)^p+a^p))≤C ∧ C≤2 ∧ (2≤a→C=2) := by
  obtain ⟨x,hx⟩:=hunit
  have L:=hC.1 (witness p a hp ha x hx)
  have U:C≤2:=hC.2 (by rintro r ⟨x,y,z,h,_,rfl⟩;exact upper p hp x y z h)
  refine ⟨L,U,fun h=>le_antisymm U ?_⟩
  have W:=witness p 2 hp (by norm_num) x hx
  have HE:(2+2:ℝ)^p/((2:ℝ)^(p-2)*((2:ℝ)^p+(2:ℝ)^p))=2:=by
    rw [show (2+2:ℝ)=2*2 by norm_num,mul_rpow (by norm_num) (by norm_num)]
    have Q:(2:ℝ)^p=4*(2:ℝ)^(p-2):=by
      calc
        _=(2:ℝ)^(2+(p-2)):=by congr 1;ring
        _=_:=by rw [rpow_add (by norm_num:0<(2:ℝ))];norm_num
    field_simp [show 0<(2:ℝ)^p by positivity,show 0<(2:ℝ)^(p-2) by positivity]
    rw [Q]
    ring
  rw [HE] at W
  obtain ⟨u,v,w,hvw,hV,hR⟩:=W
  exact hC.1 ⟨u,v,w,hvw,hV.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _)),hR⟩
#print axioms solution
end LeanMathProofs.Range1051_1100.N1084

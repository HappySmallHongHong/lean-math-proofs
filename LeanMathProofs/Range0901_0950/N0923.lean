import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic
/- Amini-Harandi–Rahimi–Rezaie, MIA 21 (2018), Theorem 4 p293,
   https://files.ele-math.com/articles/mia-21-21.pdf#page=7.
   Exact least upper bound of the geometric ratios for a nonempty unit sphere.
   sigma is the greatest lower bound of r+s over F(r,s)=1, r,s>0. -/
namespace LeanMathProofs.Range0901_0950.N0923
open Set
open scoped RealInnerProductSpace
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
def scaleSet (F:ℝ→ℝ→ℝ) : Set ℝ := {z|∃ r s:ℝ,0<r∧0<s∧F r s=1∧z=r+s}
def ratios (F:ℝ→ℝ→ℝ) : Set ℝ :=
  {z|∃ (r s:ℝ) (u v:E),0<r∧0<s∧F r s=1∧‖u‖=1∧‖v‖=1∧u≠-v∧z=‖u+v‖/‖r • u+s • v‖}
private theorem bound (r s:ℝ) (u v:E) (hr:0<r) (hs:0<s) (hu:‖u‖=1) (hv:‖v‖=1) :
    (r+s)*‖u+v‖≤2*‖r • u+s • v‖ := by
  have C:=real_inner_le_norm u v
  rw [hu,hv,mul_one] at C
  have P:=mul_nonneg (sq_nonneg (r-s)) (sub_nonneg.mpr C)
  have H:4*‖r • u+s • v‖^2-(r+s)^2*‖u+v‖^2=2*(r-s)^2*(1-inner (𝕜:=ℝ) u v) := by
    simp only [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,norm_smul,Real.norm_eq_abs,hu,hv,mul_one,sq_abs]
    ring
  have N:=mul_nonneg (show 0≤r+s by linarith) (norm_nonneg (u+v))
  nlinarith [norm_nonneg (r • u+s • v)]
theorem solution (F:ℝ→ℝ→ℝ) (σ:ℝ) (hσ:0<σ) (hglb:IsGLB (scaleSet F) σ)
    (hunit:∃ u:E,‖u‖=1) :
    IsLUB (ratios (E:=E) F) (2/σ) := by
  obtain ⟨w,hw⟩:=hunit
  have hw':w≠-w:=by
    intro H
    have H':w+w=0:=by nth_rw 1 [H]; simp
    have N:‖w+w‖=2:=by rw [←two_smul ℝ w,norm_smul]; norm_num [hw]
    rw [H',norm_zero] at N; norm_num at N
  constructor
  · intro z hz
    obtain ⟨r,s,u,v,hr,hs,hF,hu,hv,huv,rfl⟩:=hz
    have hb:=bound r s u v hr hs hu hv
    have hs':σ≤r+s:=hglb.1 ⟨r,s,hr,hs,hF,rfl⟩
    have hsum:0<‖u+v‖:=norm_pos_iff.mpr (by intro H; exact huv (eq_neg_of_add_eq_zero_left H))
    have hden:0<‖r • u+s • v‖:=by nlinarith [mul_pos (add_pos hr hs) hsum]
    apply (div_le_div_iff₀ hden hσ).mpr
    nlinarith only [hb,mul_le_mul_of_nonneg_right hs' hsum.le]
  · intro Z hZ
    have H (r s:ℝ) (hr:0<r) (hs:0<s) (hF:F r s=1) : 2/(r+s)≤Z := by
      have N:‖w+w‖=2:=by rw [←two_smul ℝ w,norm_smul]; norm_num [hw]
      have D:‖r • w+s • w‖=r+s:=by rw [←add_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (add_pos hr hs),hw,mul_one]
      apply hZ
      exact ⟨r,s,w,w,hr,hs,hF,hw,hw,hw',by rw [N,D]⟩
    have hne:(scaleSet F).Nonempty:=by
      by_contra hn
      have S:scaleSet F=∅:=Set.not_nonempty_iff_eq_empty.mp hn
      have A:σ+1∈lowerBounds (scaleSet F):=by simp [S,lowerBounds]
      have :=hglb.2 A
      linarith
    obtain ⟨z,r,s,hr,hs,hF,rfl⟩:=hne
    have hZpos:0<Z:=lt_of_lt_of_le (div_pos (by norm_num) (add_pos hr hs)) (H r s hr hs hF)
    have K:2/Z∈lowerBounds (scaleSet F):=by
      intro z hz
      obtain ⟨r',s',hr',hs',hF',rfl⟩:=hz
      apply (div_le_iff₀ hZpos).mpr
      have J:=(div_le_iff₀ (add_pos hr' hs')).mp (H r' s' hr' hs' hF')
      simpa [mul_comm] using J
    apply (div_le_iff₀ hσ).mpr
    have J:=(div_le_iff₀ hZpos).mp (hglb.2 K)
    simpa [mul_comm] using J
#print axioms solution
end LeanMathProofs.Range0901_0950.N0923

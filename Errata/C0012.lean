import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-! Chesneau 2026, DOI 10.15849/ijopcm.v19i4.99, Thm 4.1 and Cor 4.2.
Correction limited to q=2, p=0, n=3, uniform positive weights; the sufficient equality claim as printed is false.
https://ijopcm.zuj.edu.jo/index.php/IJOPCM/article/download/99/60/351#page=12 -/
namespace LeanMathProofs.Corrections.C0012
theorem counterexample :
    (1/(1+1+2:ℝ))^2+(1/(1+1+2:ℝ))^2+(2/(1+1+2:ℝ))^2 > 3*(1/(1+1+1:ℝ))^2 := by norm_num
theorem gap (a b c w : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hw : 0<w) :
    (a/(w*(a+b+c)))^2+(b/(w*(a+b+c)))^2+(c/(w*(a+b+c)))^2-3*(1/(3*w))^2 =
    ((a-b)^2+(b-c)^2+(c-a)^2)/(3*(w*(a+b+c))^2) := by
  have hs : w*(a+b+c)≠0 := by positivity
  have hw' : w≠0 := hw.ne'
  field_simp
  ring
theorem corrected (a b c w : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hw : 0<w) :
    3*(1/(3*w))^2 ≤ (a/(w*(a+b+c)))^2+(b/(w*(a+b+c)))^2+(c/(w*(a+b+c)))^2 ∧
    ((a/(w*(a+b+c)))^2+(b/(w*(a+b+c)))^2+(c/(w*(a+b+c)))^2=3*(1/(3*w))^2 ↔ a=b ∧ b=c) := by
  have h := gap a b c w ha hb hc hw
  have hn : 0≤((a-b)^2+(b-c)^2+(c-a)^2)/(3*(w*(a+b+c))^2) := by positivity
  refine ⟨by linarith,?_⟩
  constructor
  · intro he
    have hz : ((a-b)^2+(b-c)^2+(c-a)^2)/(3*(w*(a+b+c))^2)=0 := by linarith
    have hden : 3*(w*(a+b+c))^2 ≠ 0 := by positivity
    have hs := (div_eq_zero_iff.mp hz).resolve_right hden
    exact ⟨by nlinarith [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (c-a)],by nlinarith [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (c-a)]⟩
  · rintro ⟨rfl,rfl⟩
    simp only [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,zero_add,zero_div] at h
    linarith
#print axioms counterexample
#print axioms gap
#print axioms corrected
end LeanMathProofs.Corrections.C0012

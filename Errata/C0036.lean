import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-! Meštrović (2024), Eq. (2), seventh link.
https://www.teaching.matf.bg.ac.rs/vol/tm2713.pdf
https://doi.org/10.57016/TM-XDVI2817 -/
namespace LeanMathProofs.Corrections.C0036
noncomputable def H (a b : ℝ) := 2*a*b/(a+b)
noncomputable def G (a b : ℝ) := Real.sqrt (a*b)
noncomputable def A (a b : ℝ) := (a+b)/2
noncomputable def Q (a b : ℝ) := Real.sqrt ((a^2+b^2)/2)
theorem counterexample :
    (Q 1 100+G 1 100)/2 < Real.sqrt (((Q 1 100)^2+(H 1 100)^2)/2) := by
  have hQ : (Q 1 100)^2=(10001/2:ℝ) := by unfold Q; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hQn : 0≤Q 1 100 := Real.sqrt_nonneg _
  have hQb : Q 1 100 < 71 := by nlinarith
  have hG : G 1 100 = 10 := by unfold G; rw [show (1:ℝ)*100=10^2 by norm_num,Real.sqrt_sq (by norm_num)]
  have hS : (Real.sqrt (((Q 1 100)^2+(H 1 100)^2)/2))^2=((Q 1 100)^2+(H 1 100)^2)/2 := Real.sq_sqrt (by positivity)
  have hSn : 0≤Real.sqrt (((Q 1 100)^2+(H 1 100)^2)/2) := Real.sqrt_nonneg _
  have hSb : 50<Real.sqrt (((Q 1 100)^2+(H 1 100)^2)/2) := by nlinarith [sq_nonneg (H 1 100)]
  rw [hG]
  linarith
theorem gap (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    (A a b)^2-((Q a b)^2+(H a b)^2)/2=a*b*(a-b)^2/(2*(a+b)^2) := by
  unfold A Q H
  rw [Real.sq_sqrt (by positivity)]
  field_simp [ne_of_gt (show 0<a+b by positivity)]
  ring
theorem corrected_link (a b : ℝ) (ha : 0<a) (hb : 0<b) :
    Real.sqrt (((Q a b)^2+(H a b)^2)/2)≤A a b ∧
    (Real.sqrt (((Q a b)^2+(H a b)^2)/2)=A a b ↔ a=b) := by
  have he := gap a b ha hb
  have hA : 0≤A a b := by unfold A; positivity
  have hS : 0≤Real.sqrt (((Q a b)^2+(H a b)^2)/2) := Real.sqrt_nonneg _
  have hSq := Real.sq_sqrt (show 0≤((Q a b)^2+(H a b)^2)/2 by positivity)
  have hn : 0≤a*b*(a-b)^2/(2*(a+b)^2) := by positivity
  refine ⟨by nlinarith,?_⟩
  constructor
  · intro h
    rw [h] at hSq
    have hz : a*b*(a-b)^2/(2*(a+b)^2)=0 := by linarith
    have hd : 2*(a+b)^2≠0 := by positivity
    have hnum := (div_eq_zero_iff.mp hz).resolve_right hd
    have hab : a*b≠0 := by positivity
    have hsq : (a-b)^2=0 := (mul_eq_zero.mp hnum).resolve_left hab
    nlinarith
  · intro h
    subst b
    simp only [sub_self,zero_pow (by decide : (2:ℕ)≠0),mul_zero,zero_div] at he
    nlinarith
#print axioms counterexample
#print axioms gap
#print axioms corrected_link
end LeanMathProofs.Corrections.C0036

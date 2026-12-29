import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-! Radulescu et al. (2012), Theorem 2.3. https://files.ele-math.com/articles/mia-15-16.pdf#page=3 -/
namespace LeanMathProofs.Range0301_0350.N0315
noncomputable def sp (p x : ℝ) : ℝ := if 0≤x then x^p else -(-x)^p
noncomputable def H (a t : ℝ) := Real.log (t^a+((t-1)/2)^a)/Real.log (2*(t-1)/(t+1))
theorem pointwise (a b : ℝ) (_ha : 0<a) (_hb : 0<b)
    (h : ∀ x y z : ℝ, 0≤sp a x*sp b (x+y)+sp a y*sp b (y+z)+sp a z*sp b (z+x))
    (t : ℝ) (ht : 3<t) : b≤H a t := by
  have h0 := h (-1) t (-(t-1)/2)
  have h1 : 0≤t-1 := by linarith
  have h2 : 0≤t+1 := by linarith
  have h3 : 0≤t := by linarith
  have h4 : ¬ 0≤-(t-1)/2 := by linarith
  have h5 : ¬ 0≤-(t-1)/2+-1 := by linarith
  have he1 : -1+t=t-1 := by ring
  have he2 : t+-(t-1)/2=(t+1)/2 := by ring
  have he3 : -(-(t-1)/2+-1)=(t+1)/2 := by ring
  have he4 : -(-(t-1)/2)=(t-1)/2 := by ring
  have hp2 : 0≤(t+1)/2 := by linarith
  unfold sp at h0
  rw [if_neg (by norm_num : ¬ (0:ℝ)≤-1),he1,if_pos h1,if_pos h3,he2,if_pos hp2,if_neg h4,if_neg h5,he3,he4] at h0
  norm_num at h0
  let u := (t+1)/2
  let v := t-1
  have hu : 0<u := by dsimp [u]; linarith
  have hv : 0<v := by dsimp [v]; linarith
  have hineq : v^b ≤ (t^a+((t-1)/2)^a)*u^b := by dsimp [u,v]; nlinarith only [h0]
  have hdiv : (v/u)^b ≤ t^a+((t-1)/2)^a := by
    rw [Real.div_rpow hv.le hu.le]
    exact (div_le_iff₀ (Real.rpow_pos_of_pos hu b)).2 hineq
  have he : v/u=2*(t-1)/(t+1) := by dsimp [u,v]; field_simp [show t+1≠0 by linarith]; ring
  have hratio : 1<v/u := (lt_div_iff₀ hu).2 (by dsimp [u,v]; linarith)
  have hl := Real.log_le_log (Real.rpow_pos_of_pos (by linarith : 0<v/u) b) hdiv
  rw [Real.log_rpow (by linarith : 0<v/u),he] at hl
  unfold H
  apply (le_div_iff₀ (Real.log_pos (he ▸ hratio))).2
  exact hl
theorem solution (a b : ℝ) (ha : 0<a) (hb : 0<b)
    (h : ∀ x y z : ℝ, 0≤sp a x*sp b (x+y)+sp a y*sp b (y+z)+sp a z*sp b (z+x)) :
    b≤sInf (H a '' Set.Ioi 3) := by
  apply le_csInf
  · exact ⟨H a 4,4,by norm_num,rfl⟩
  · rintro _ ⟨t,ht,rfl⟩
    exact pointwise a b ha hb h t ht
#print axioms pointwise
#print axioms solution
end LeanMathProofs.Range0301_0350.N0315

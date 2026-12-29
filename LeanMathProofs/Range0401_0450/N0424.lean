import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! CEMC Euclid 2025 Q7(b).
https://cemc.uwaterloo.ca/sites/default/files/documents/2025/2025EuclidContest.html
Solve the quadratic and decimal-log equations over their positive real domain.
-/
namespace LeanMathProofs.Range0401_0450.N0424

noncomputable def lg (x : ℝ) := Real.log x / Real.log 10

theorem product_iff (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    lg x ^ 2 + 2 * lg x * lg y + lg y ^ 2 = 4 ↔
      x*y = 100 ∨ x*y = 1/100 := by
  have hL : 0 < Real.log (10:ℝ) := Real.log_pos (by norm_num)
  have hs : lg x + lg y = Real.log (x*y) / Real.log 10 := by
    unfold lg
    rw [Real.log_mul hx.ne' hy.ne', add_div]
  have h100 : Real.log (100:ℝ) = 2 * Real.log 10 := by
    rw [show (100:ℝ) = 10^2 by norm_num, Real.log_pow]
    norm_num
  have h001 : Real.log (1/100:ℝ) = -(2 * Real.log 10) := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, h100, zero_sub]
  constructor
  · intro h
    have hfac : (lg x+lg y-2)*(lg x+lg y+2)=0 := by nlinarith only [h]
    rcases mul_eq_zero.mp hfac with h2|hn2
    · left
      have hquot : Real.log (x*y)/Real.log 10 = 2 := by rw [← hs]; linarith
      have hlog : Real.log (x*y) = Real.log 100 := by
        rw [h100]
        exact (div_eq_iff hL.ne').mp hquot
      have he := congrArg Real.exp hlog
      simpa [Real.exp_log (mul_pos hx hy), Real.exp_log (by norm_num : (0:ℝ)<100)] using he
    · right
      have hquot : Real.log (x*y)/Real.log 10 = -2 := by rw [← hs]; linarith
      have hlog : Real.log (x*y) = Real.log (1/100) := by
        rw [h001]
        calc
          Real.log (x*y) = (-2)*Real.log 10 := (div_eq_iff hL.ne').mp hquot
          _ = - (2*Real.log 10) := by ring
      have he := congrArg Real.exp hlog
      rw [Real.exp_log (mul_pos hx hy), Real.exp_log (by norm_num : (0:ℝ)<1/100)] at he
      exact he
  · intro h
    rcases h with h|h
    · have hsum : lg x+lg y=2 := by rw [hs,h,h100]; field_simp
      nlinarith only [congrArg (fun t : ℝ => t^2) hsum]
    · have hsum : lg x+lg y=-2 := by rw [hs,h,h001]; field_simp
      nlinarith only [congrArg (fun t : ℝ => t^2) hsum]

theorem solution (x y : ℝ) :
    (0<x ∧ 0<y ∧ x^2-8*x*y+16*y^2=0 ∧
      lg x^2 + 2*lg x*lg y + lg y^2 = 4) ↔
    ((x=20 ∧ y=5) ∨ (x=1/5 ∧ y=1/20)) := by
  constructor
  · rintro ⟨hx,hy,hq,hl⟩
    have hxy : x=4*y := by
      have hsq : (x-4*y)^2=0 := by nlinarith only [hq]
      have hz : x-4*y=0 := sq_eq_zero_iff.mp hsq
      linarith
    rcases (product_iff x y hx hy).mp hl with hp|hp
    · left
      have he : y=5 := by nlinarith [show 0 ≤ (y-5)^2 by positivity]
      exact ⟨by linarith,he⟩
    · right
      have he : y=1/20 := by nlinarith [show 0 ≤ (y-1/20)^2 by positivity]
      exact ⟨by linarith,he⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · refine ⟨by norm_num,by norm_num,by norm_num,?_⟩
      exact (product_iff _ _ (by norm_num) (by norm_num)).mpr (Or.inl (by norm_num))
    · refine ⟨by norm_num,by norm_num,by norm_num,?_⟩
      exact (product_iff _ _ (by norm_num) (by norm_num)).mpr (Or.inr (by norm_num))
#print axioms product_iff
#print axioms solution
end LeanMathProofs.Range0401_0450.N0424

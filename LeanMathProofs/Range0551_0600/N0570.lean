import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic
namespace LeanMathProofs.Range0551_0600.N0570
/-- Exact set of integer outputs of x²−3⌊x⌋ on the nth floor interval. -/
theorem solution (n k : ℤ) (hn : 0 < n) :
    (∃ x : ℝ, ⌊x⌋ = n ∧ x^2 - 3*(⌊x⌋ : ℝ) = (k : ℝ)) ↔
      n^2-3*n ≤ k ∧ k ≤ n^2-n := by
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  constructor
  · rintro ⟨x,hf,hx⟩
    have hb : (n:ℝ) ≤ x := by rw [← hf]; exact Int.floor_le x
    have ht : x < (n:ℝ)+1 := by rw [← hf]; exact Int.lt_floor_add_one x
    rw [hf] at hx
    have lo : (n:ℝ)^2 ≤ x^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ x+n by linarith)]
    have hi : x^2 < ((n:ℝ)+1)^2 := by nlinarith [mul_pos (sub_pos.mpr ht) (show 0 < x+n+1 by linarith)]
    constructor
    · exact_mod_cast (show (n:ℝ)^2-3*n ≤ k by linarith)
    · have h : k < n^2-n+1 := by exact_mod_cast (show (k:ℝ) < (n:ℝ)^2-n+1 by nlinarith)
      omega
  · rintro ⟨hl,hu⟩
    have hlR : (n:ℝ)^2-3*n ≤ k := by exact_mod_cast hl
    have huR : (k:ℝ) ≤ (n:ℝ)^2-n := by exact_mod_cast hu
    let x := Real.sqrt ((k:ℝ)+3*n)
    have harg : 0 ≤ (k:ℝ)+3*n := by nlinarith
    have hs : x^2 = (k:ℝ)+3*n := Real.sq_sqrt harg
    have hx : 0 ≤ x := Real.sqrt_nonneg _
    have hb : (n:ℝ) ≤ x := by
      by_contra! h
      nlinarith [mul_pos (sub_pos.mpr h) (show 0 < n+x by linarith)]
    have ht : x < (n:ℝ)+1 := by
      by_contra! h
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ x+n+1 by linarith)]
    have hf : ⌊x⌋ = n := Int.floor_eq_iff.mpr ⟨hb,ht⟩
    exact ⟨x,hf,by rw [hf,hs]; ring⟩
#print axioms solution
end LeanMathProofs.Range0551_0600.N0570

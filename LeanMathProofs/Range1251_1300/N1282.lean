import Mathlib.Tactic
import Mathlib.Data.Real.Sqrt
open scoped BigOperators
namespace LeanMathProofs.Range1251_1300.N1282
/-- Zhang–Liu–Song, Mathematics 14 (2026), 3023, Theorem 1, nonnegative
parameter branch. Ordered positive edge-degree coordinates generalize
the graph-specific formula. Negative-parameter branches not asserted. -/
theorem bounds {ι : Type*} (s : Finset ι) (x y : ι→ℝ) (δ Δ lam : ℝ)
    (hd : 0<δ) (hD : δ≤Δ) (hlam : 0≤lam) (hδ : ∀ i∈s,δ≤x i)
    (hxy : ∀ i∈s,x i≤y i) (hΔ : ∀ i∈s,y i≤Δ) :
    (Real.sqrt 2/(Δ*Real.sqrt (2+lam)))*(∑ i∈s,Real.sqrt (x i^2+y i^2+lam*x i*y i))
      ≤ (∑ i∈s,Real.sqrt (x i^2+y i^2)/x i) ∧
    (∑ i∈s,Real.sqrt (x i^2+y i^2)/x i) ≤
      (Real.sqrt (δ^2+Δ^2)/(δ*Real.sqrt (δ^2+Δ^2+lam*δ*Δ)))*
        (∑ i∈s,Real.sqrt (x i^2+y i^2+lam*x i*y i)) := by
  have hΔp : 0<Δ := hd.trans_le hD
  have hL (i : ι) (hi : i∈s) :
      (Real.sqrt 2/(Δ*Real.sqrt (2+lam)))*Real.sqrt (x i^2+y i^2+lam*x i*y i)
        ≤ Real.sqrt (x i^2+y i^2)/x i := by
    have hx : 0<x i := hd.trans_le (hδ i hi)
    have hy : 0<y i := hx.trans_le (hxy i hi)
    let A := x i^2+y i^2
    let B := A+lam*x i*y i
    have hA : 0≤A := by dsimp [A]; positivity
    have hB : 0≤B := by dsimp [B,A]; positivity
    have hT : 0<2+lam := by linarith
    have hratio : 2*B≤(2+lam)*A := by
      dsimp [B,A]
      nlinarith [mul_nonneg hlam (sq_nonneg (x i-y i))]
    have hs : Real.sqrt 2*Real.sqrt B≤Real.sqrt (2+lam)*Real.sqrt A := by
      apply (sq_le_sq₀ (by positivity) (by positivity)).1
      rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sq_sqrt hB,
        Real.sq_sqrt hT.le,Real.sq_sqrt hA]
      exact hratio
    change (Real.sqrt 2/(Δ*Real.sqrt (2+lam)))*Real.sqrt B≤Real.sqrt A/x i
    have hg : 0<Real.sqrt (2+lam) := Real.sqrt_pos.2 hT
    calc
      _ = (Real.sqrt 2*Real.sqrt B)/(Δ*Real.sqrt (2+lam)) := by ring
      _ ≤ (Real.sqrt (2+lam)*Real.sqrt A)/(Δ*Real.sqrt (2+lam)) :=
        div_le_div_of_nonneg_right hs (by positivity)
      _ = Real.sqrt A/Δ := by field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_left (Real.sqrt_nonneg A) hx ((hxy i hi).trans (hΔ i hi))
  have hU (i : ι) (hi : i∈s) :
      Real.sqrt (x i^2+y i^2)/x i ≤
      (Real.sqrt (δ^2+Δ^2)/(δ*Real.sqrt (δ^2+Δ^2+lam*δ*Δ)))*
        Real.sqrt (x i^2+y i^2+lam*x i*y i) := by
    have hx : 0<x i := hd.trans_le (hδ i hi)
    have hy : 0<y i := hx.trans_le (hxy i hi)
    let A := x i^2+y i^2
    let B := A+lam*x i*y i
    let C := δ^2+Δ^2
    let D := C+lam*δ*Δ
    have hA : 0≤A := by dsimp [A]; positivity
    have hB : 0≤B := by dsimp [B,A]; positivity
    have hC : 0≤C := by dsimp [C]; positivity
    have hD' : 0<D := by dsimp [D,C]; positivity
    have h1 : δ*y i≤Δ*x i :=
      (mul_le_mul_of_nonneg_left (hΔ i hi) hd.le).trans
        (by rw [mul_comm δ Δ]; exact mul_le_mul_of_nonneg_left (hδ i hi) hΔp.le)
    have h2 : δ*x i≤Δ*y i :=
      (mul_le_mul_of_nonneg_left (hxy i hi) hd.le).trans
        (mul_le_mul_of_nonneg_right hD hy.le)
    have hh : δ*Δ*A≤C*(x i*y i) := by
      dsimp [A,C]
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
    have hratio : D*A≤C*B := by
      dsimp [D,B]
      nlinarith [mul_nonneg hlam (sub_nonneg.mpr hh)]
    have hs : Real.sqrt D*Real.sqrt A≤Real.sqrt C*Real.sqrt B := by
      apply (sq_le_sq₀ (by positivity) (by positivity)).1
      rw [mul_pow,mul_pow,Real.sq_sqrt hD'.le,Real.sq_sqrt hA,Real.sq_sqrt hC,Real.sq_sqrt hB]
      exact hratio
    have hg : 0<Real.sqrt D := Real.sqrt_pos.2 hD'
    change Real.sqrt A/x i ≤ (Real.sqrt C/(δ*Real.sqrt D))*Real.sqrt B
    calc
      _ ≤ Real.sqrt A/δ := div_le_div_of_nonneg_left (Real.sqrt_nonneg A) hd (hδ i hi)
      _ = (Real.sqrt D*Real.sqrt A)/(δ*Real.sqrt D) := by field_simp; ring
      _ ≤ (Real.sqrt C*Real.sqrt B)/(δ*Real.sqrt D) :=
        div_le_div_of_nonneg_right hs (by positivity)
      _ = _ := by ring
  constructor
  · rw [Finset.mul_sum]; exact Finset.sum_le_sum hL
  · rw [Finset.mul_sum]; exact Finset.sum_le_sum hU
#print axioms bounds
end LeanMathProofs.Range1251_1300.N1282

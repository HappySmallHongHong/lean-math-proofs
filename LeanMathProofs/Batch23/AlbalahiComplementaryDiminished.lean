import Mathlib.Tactic
namespace Batch23.AlbalahiComplementaryDiminished
open scoped BigOperators
-- Albalahi et al., DML16 (2025), Proposition 3.1, p.113.
-- Formula uses endpoint ordering a≤b; this is the finite-edge exact pair of bounds.
noncomputable def cdso (a b : ℝ) := Real.sqrt (a^2+b^2)/b
private theorem point (a b Δ : ℝ) (ha : 1≤a) (hab : a≤b) (hb : b≤Δ) :
    Real.sqrt (Δ^2+1)/Δ ≤ cdso a b ∧ cdso a b ≤ Real.sqrt 2 := by
  have hb0 : 0<b := by linarith
  have hd0 : 0<Δ := by linarith
  have h1 : 1/Δ ≤ a/b := (div_le_div_iff₀ hd0 hb0).2 (by nlinarith [mul_nonneg (show 0≤Δ by linarith) (show 0≤a-1 by linarith)])
  have h2 : a/b≤1 := (div_le_iff₀ hb0).2 (by linarith)
  have h3 : 0≤a/b := by positivity
  have he (x y : ℝ) (hy : 0<y) :
      Real.sqrt (x^2+y^2)/y = Real.sqrt (1+(x/y)^2) := by
    calc
      Real.sqrt (x^2+y^2)/y = Real.sqrt ((x^2+y^2)/y^2) := by rw [Real.sqrt_div (by positivity), Real.sqrt_sq_eq_abs, abs_of_pos hy]
      _ = _ := by congr 1; field_simp [hy.ne']; ring
  have he' : Real.sqrt (Δ^2+1)/Δ = Real.sqrt (1+(1/Δ)^2) := by
    rw [show Δ^2+1=1^2+Δ^2 by ring]
    exact he 1 Δ hd0
  unfold cdso
  rw [he a b hb0, he']
  constructor
  · apply Real.sqrt_le_sqrt
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0≤a/b+1/Δ by positivity)]
  · apply Real.sqrt_le_sqrt
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (show 0≤1+a/b by positivity)]
theorem solution {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (Δ : ℝ)
    (ha : ∀ i∈s,1≤a i) (hab : ∀ i∈s,a i≤b i) (hb : ∀ i∈s,b i≤Δ) :
    (s.card:ℝ)*(Real.sqrt (Δ^2+1)/Δ) ≤ ∑ i∈s, cdso (a i) (b i) ∧
    (∑ i∈s, cdso (a i) (b i)) ≤ (s.card:ℝ)*Real.sqrt 2 := by
  have H : ∀ i∈s, _ := fun i hi => point (a i) (b i) Δ (ha i hi) (hab i hi) (hb i hi)
  have hc1 : (∑ _i∈s, Real.sqrt (Δ^2+1)/Δ)=(s.card:ℝ)*(Real.sqrt (Δ^2+1)/Δ) := by simp
  have hc2 : (∑ _i∈s, Real.sqrt 2)=(s.card:ℝ)*Real.sqrt 2 := by simp
  rw [← hc1,← hc2]
  exact ⟨Finset.sum_le_sum (fun i hi => (H i hi).1),Finset.sum_le_sum (fun i hi => (H i hi).2)⟩
#print axioms solution
end Batch23.AlbalahiComplementaryDiminished

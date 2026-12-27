import Mathlib.Tactic
namespace Batch23.AzariMultiplicativeSomborBounds
open scoped BigOperators
-- Azari & Falahati-Nezhad, JMI20(2026), Theorem 1 p.430: degree-pair multiset form.
noncomputable def term (x y : ℝ) := Real.sqrt (x^2+y^2)
theorem solution {ι : Type*} (s : Finset ι) (a b : ι → ℝ) (δ Δ : ℝ)
    (hδ : 0<δ) (ha : ∀ i ∈ s, δ ≤ a i ∧ a i ≤ Δ)
    (hb : ∀ i ∈ s, δ ≤ b i ∧ b i ≤ Δ) :
    (Real.sqrt 2 * δ)^s.card ≤ ∏ i ∈ s, term (a i) (b i) ∧
    (∏ i ∈ s, term (a i) (b i)) ≤ (Real.sqrt 2*Δ)^s.card := by
  have p2 : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hp : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have H : ∀ i ∈ s, Real.sqrt 2*δ ≤ term (a i) (b i) ∧ term (a i) (b i) ≤ Real.sqrt 2*Δ := by
    intro i hi
    obtain ⟨h1,h2⟩ := ha i hi
    obtain ⟨h3,h4⟩ := hb i hi
    have ha0 : 0≤a i := by linarith
    have hb0 : 0≤b i := by linarith
    have hd0 : 0≤Δ := by linarith
    have hsq : (term (a i) (b i))^2 = (a i)^2+(b i)^2 := Real.sq_sqrt (by positivity)
    have hnon : 0≤term (a i) (b i) := Real.sqrt_nonneg _
    refine ⟨?_,?_⟩
    · nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0≤ a i+δ by positivity),
        mul_nonneg (sub_nonneg.mpr h3) (show 0≤b i+δ by positivity),
        show 0≤Real.sqrt 2*δ by positivity]
    · nlinarith [mul_nonneg (sub_nonneg.mpr h2) (show 0≤Δ+a i by positivity),
        mul_nonneg (sub_nonneg.mpr h4) (show 0≤Δ+b i by positivity),
        show 0≤Real.sqrt 2*Δ by positivity]
  constructor
  · rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => by positivity) (fun i hi => (H i hi).1)
  · rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun i _ => Real.sqrt_nonneg _) (fun i hi => (H i hi).2)
#print axioms solution
end Batch23.AzariMultiplicativeSomborBounds

import Mathlib
namespace LeanMathProofs.Range1701_1750.N1728
/- Shiu, Lau, Ng, Gao, Schaefer, JCMCC131 (2026), Theorem2.1: label range and distinctness imply top labels are vertices and independent; bottom labels cannot be adjacent. -/
theorem top_not_edge (k p q x y e : ℤ)
    (hx : k ≤ x ∧ x ≤ k+p+q-1)
    (hy : k ≤ y ∧ y ≤ k+p+q-1)
    (he : e = |x-y|) : e < p+q := by
  rw [he, abs_lt]
  omega
theorem top_independent (k p q x y e : ℤ)
    (hx : p+q≤x ∧ x≤k+p+q-1) (hy : p+q≤y ∧ y≤k+p+q-1)
    (he : e=|x-y|) (hel : k≤e) : False := by
  have h : |x-y| < k := by rw [abs_lt]; omega
  omega
theorem bottom_independent (k x y e : ℤ)
    (hx : k≤x ∧ x≤2*k) (hy : k≤y ∧ y≤2*k)
    (he : e=|x-y|) (hel : k≤e) (hneX : e≠x) (hneY : e≠y) : False := by
  rcases le_total x y with hxy|hyx
  · rw [abs_of_nonpos (by omega : x-y≤0)] at he
    omega
  · rw [abs_of_nonneg (by omega : 0≤x-y)] at he
    omega
theorem example_labeling : (2:ℤ)=|3-5| ∧ (1:ℤ)=|5-4| ∧ ({1,2,3,4,5}:Finset ℤ).card=5 := by decide
theorem top_vertices {V E:Type*} (lab:Sum V E→ℤ) (ends:E→V×V)
    (k p q z:ℤ)
    (range:∀ a,k≤lab a ∧ lab a≤k+p+q-1)
    (edge:∀ e,lab (.inr e)=|lab (.inl (ends e).1)-lab (.inl (ends e).2)|)
    (hcover : ∃ a, lab a=z) (hz:p+q≤z) : ∃ v,lab (.inl v)=z := by
  rcases hcover with ⟨a,ha⟩
  cases a with
  | inl v => exact ⟨v,ha⟩
  | inr e =>
    have hh:=top_not_edge k p q (lab (.inl (ends e).1)) (lab (.inl (ends e).2)) (lab (.inr e)) (range _) (range _) (edge e)
    omega
#print axioms top_vertices
#print axioms top_not_edge
#print axioms top_independent
#print axioms bottom_independent
#print axioms example_labeling
end LeanMathProofs.Range1701_1750.N1728

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! CEMC Hypatia 2017 Q3(d). For nonzero k, intersect y=-x²+kx
and x=y²/k³+y/k. The non-origin point is (2k,-2k²); the locus
is y=-x²/2 with the origin excluded. -/
namespace LeanMathProofs.Range0901_0950.N0903
theorem intersections (k x y : ℝ) (hk : k≠0) :
    (y= -x^2+k*x ∧ x=y^2/k^3+y/k) ↔
      (x=0 ∧ y=0) ∨ (x=2*k ∧ y= -2*k^2) := by
  constructor
  · rintro ⟨h1,h2⟩
    have h2' : k^3*x=y^2+k^2*y := by
      rw [h2]
      field_simp [hk]
      ring
    have hv : y^3*(y+2*k^2)=0 := by
      have hx' : k^3*x=y^2+k^2*y := h2'
      calc
        _ = (y^2+k^2*y)^2-k^4*(y^2+k^2*y)+k^6*y := by ring
        _ = (k^3*x)^2-k^4*(k^3*x)+k^6*y := by rw [← hx']
        _ = k^6*(x^2-k*x+y) := by ring
        _ = 0 := by rw [h1]; ring
    rcases mul_eq_zero.mp hv with hz|hz
    · have hy : y=0 := by simpa using hz
      left
      refine ⟨?_,hy⟩
      rw [hy] at h2
      simpa using h2
    · have hy : y= -2*k^2 := by linarith
      right
      refine ⟨?_,hy⟩
      rw [hy] at h2
      rw [h2]
      field_simp [hk]
      ring
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · simp
    · constructor
      · ring
      · field_simp [hk]
        ring

theorem locus (x y : ℝ) :
    (∃ k : ℝ, k≠0 ∧ (x≠0 ∨ y≠0) ∧ y= -x^2+k*x ∧ x=y^2/k^3+y/k) ↔
      x≠0 ∧ y= -(x^2)/2 := by
  constructor
  · rintro ⟨k,hk,hn,h1,h2⟩
    rcases (intersections k x y hk).mp ⟨h1,h2⟩ with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simp at hn
    · exact ⟨mul_ne_zero (by norm_num) hk,by ring⟩
  · rintro ⟨hx,hy⟩
    have hk : x/2≠0 := div_ne_zero hx (by norm_num)
    refine ⟨x/2,hk,Or.inl hx,(intersections (x/2) x y hk).mpr ?_⟩
    right
    constructor <;> nlinarith
#print axioms intersections
#print axioms locus
end LeanMathProofs.Range0901_0950.N0903

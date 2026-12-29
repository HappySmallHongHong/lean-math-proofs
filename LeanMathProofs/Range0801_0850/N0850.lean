import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
/-! CEMC Hypatia 2021 Q4(c). Positive integer right triangle lengths.
The area condition A=3P is equivalent to xy=6P. Classify unordered legs
by ordering x≤y, using (x-12)(y-12)=72. -/
namespace LeanMathProofs.Range0801_0850.N0850
def listed (x y z : ℤ) : Prop :=
  (x=13 ∧ y=84 ∧ z=85) ∨ (x=14 ∧ y=48 ∧ z=50) ∨
  (x=15 ∧ y=36 ∧ z=39) ∨ (x=16 ∧ y=30 ∧ z=34) ∨
  (x=18 ∧ y=24 ∧ z=30) ∨ (x=20 ∧ y=21 ∧ z=29)

theorem ordered_answer (x y z : ℤ) (hxy : x≤y) :
    (0<x ∧ 0<y ∧ 0<z ∧ x^2+y^2=z^2 ∧ x*y=6*(x+y+z)) ↔ listed x y z := by
  constructor
  · rintro ⟨hx,hy,hz,hpy,ha⟩
    have hzx : x<z := by
      by_contra! h
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0≤x+z by omega),
        mul_pos hy hy]
    have hzy : y<z := by
      by_contra! h
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0≤y+z by omega),
        mul_pos hx hx]
    have hprod : (x+y-z-12)*(x+y+z)=0 := by nlinarith
    have he := (mul_eq_zero.mp hprod).resolve_right (by omega : x+y+z≠0)
    have h12x : 12<x := by omega
    have h12y : 12<y := by omega
    have hfac : (x-12)*(y-12)=72 := by nlinarith
    have hbound : x≤84 := by
      nlinarith [mul_nonneg (show 0≤x-12 by omega) (show 0≤y-13 by omega)]
    have hd : (x-12) ∣ 72 := ⟨y-12,hfac.symm⟩
    unfold listed
    interval_cases x <;> norm_num at hd hfac he hxy ⊢ <;> omega
  · unfold listed
    rintro (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩) <;> norm_num

theorem answer (x y z : ℤ) :
    (0<x ∧ 0<y ∧ 0<z ∧ x^2+y^2=z^2 ∧ x*y=6*(x+y+z)) ↔
      listed x y z ∨ listed y x z := by
  by_cases hxy : x≤y
  · constructor
    · exact fun h => Or.inl ((ordered_answer x y z hxy).mp h)
    · rintro (h|h)
      · exact (ordered_answer x y z hxy).mpr h
      · unfold listed at h
        rcases h with (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩) <;> norm_num
  · have hyx : y≤x := by omega
    have he := ordered_answer y x z hyx
    constructor
    · intro h
      apply Or.inr (he.mp _)
      rcases h with ⟨hx,hy,hz,hpy,ha⟩
      exact ⟨hy,hx,hz,by linarith,by linarith⟩
    · rintro (h|h)
      · unfold listed at h
        rcases h with (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩) <;> norm_num
      · obtain ⟨hy,hx,hz,hpy,ha⟩ := he.mpr h
        exact ⟨hx,hy,hz,by linarith,by linarith⟩
#print axioms ordered_answer
#print axioms answer
end LeanMathProofs.Range0801_0850.N0850

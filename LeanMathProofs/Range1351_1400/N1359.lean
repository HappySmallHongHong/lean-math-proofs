import Mathlib.Tactic
/-! Dixon (1950), Analysis of extreme values, r10 gap/range ratios.
Four ordered observations a≤b≤c≤d with a<d; low and high
extreme gap scores. Deterministic identities, no testing threshold. -/
namespace LeanMathProofs.Range1351_1400.N1359
noncomputable def low (a b d : ℝ) := (b-a)/(d-a)
noncomputable def high (a c d : ℝ) := (d-c)/(d-a)

theorem complement {a b c d : ℝ} (had : a<d) :
    1-low a b d-high a c d=(c-b)/(d-a) := by
  have hp : 0<d-a := sub_pos.mpr had
  unfold low high
  field_simp

theorem combined_bound {a b c d : ℝ} (hab : a≤b) (hbc : b≤c) (hcd : c≤d) (had : a<d) :
    0≤low a b d ∧ 0≤high a c d ∧ low a b d+high a c d≤1 := by
  have h := complement had (b:=b) (c:=c)
  have hp := sub_pos.mpr had
  have hbc' : 0≤c-b := sub_nonneg.mpr hbc
  have h₀ : 0≤(c-b)/(d-a) := by positivity
  refine ⟨?_,?_,by linarith⟩
  · unfold low; exact div_nonneg (sub_nonneg.mpr hab) hp.le
  · unfold high; exact div_nonneg (sub_nonneg.mpr hcd) hp.le

theorem combined_equality {a b c d : ℝ} (had : a<d) :
    low a b d+high a c d=1 ↔ b=c := by
  have h := complement had (b:=b) (c:=c)
  have hp := sub_pos.mpr had
  constructor
  · intro he
    have hz : (c-b)/(d-a)=0 := by linarith
    have he' := (div_eq_zero_iff.mp hz).resolve_right hp.ne'
    linarith
  · rintro rfl
    rw [sub_self,zero_div] at h
    linarith

theorem affine_invariance {a b c d k t : ℝ} (had : a<d) (hk : 0<k) :
    low (k*a+t) (k*b+t) (k*d+t)=low a b d ∧
    high (k*a+t) (k*c+t) (k*d+t)=high a c d := by
  have hp : 0<d-a := sub_pos.mpr had
  have hq : 0<k*d+t-(k*a+t) := by nlinarith [mul_pos hk hp]
  constructor <;> simp only [low,high] <;> apply (div_eq_div_iff hq.ne' hp.ne').2 <;> ring

theorem witness : low 0 2 10=1/5 ∧ high 0 7 10=3/10 := by norm_num [low,high]
#print axioms complement
#print axioms combined_bound
#print axioms combined_equality
#print axioms affine_invariance
#print axioms witness
end LeanMathProofs.Range1351_1400.N1359

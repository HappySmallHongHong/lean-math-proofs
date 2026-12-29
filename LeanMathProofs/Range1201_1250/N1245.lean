import Mathlib.Tactic
/-! Chapman (1951) two-event capture-recapture abundance estimator
((a+1)(b+1))/(m+1)-1, with sample sizes a,b and overlap m; closed
population and the design assumptions are empirical premises, not
deduced here. Real-valued formula on valid nonnegative counts. -/
namespace LeanMathProofs.Range1201_1250.N1245
def Valid (a b m : ℝ) := 0≤m ∧ m≤a ∧ m≤b
noncomputable def estimate (a b m : ℝ) := (a+1)*(b+1)/(m+1)-1

theorem excess_over_union {a b m : ℝ} (h : Valid a b m) :
    estimate a b m-(a+b-m)=(a-m)*(b-m)/(m+1) := by
  have hm : m+1 ≠ 0 := by have := h.1; positivity
  unfold estimate
  field_simp
  ring

theorem lower_bound {a b m : ℝ} (h : Valid a b m) :
    a+b-m≤estimate a b m := by
  have hp : 0 ≤ (a-m)*(b-m)/(m+1) := by
    have hm := h.1
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr h.2.1) (sub_nonneg.mpr h.2.2))
      (by positivity)
  linarith [excess_over_union h]

theorem full_overlap_characterizes {a b m : ℝ} (h : Valid a b m) :
    estimate a b m=a+b-m ↔ m=a ∨ m=b := by
  have hm : m+1 ≠ 0 := by have := h.1; positivity
  constructor
  · intro he
    have hzero : (a-m)*(b-m)/(m+1)=0 := by rw [← excess_over_union h,he]; ring
    have hz : (a-m)*(b-m)=0 := (div_eq_zero_iff.mp hzero).resolve_right hm
    rcases mul_eq_zero.mp hz with hp|hp
    · left; linarith
    · right; linarith
  · intro he
    have hh := excess_over_union h
    rcases he with he|he
    · have hz : a-m=0 := by linarith
      rw [hz,zero_mul,zero_div] at hh
      linarith
    · have hz : b-m=0 := by linarith
      rw [hz,mul_zero,zero_div] at hh
      linarith

theorem nontrivial_model : Valid 10 8 4 ∧ estimate 10 8 4=94/5 := by
  norm_num [Valid,estimate]
#print axioms excess_over_union
#print axioms lower_bound
#print axioms full_overlap_characterizes
#print axioms nontrivial_model
end LeanMathProofs.Range1201_1250.N1245

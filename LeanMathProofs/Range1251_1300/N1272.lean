import Mathlib.Tactic
namespace LeanMathProofs.Range1251_1300.N1272
variable {R : Type*} [Ring R]
/-- Salim–Mahmood–Ali, IJMM 2025, 3682352, Proposition 2:
strong weak-two-involution clean rings of characteristic three are tripotent.
We express characteristic three as 3=0, enough for the conclusion. -/
theorem tripotent (h3 : (3:R)=0)
    (h : ∀ x : R, ∃ u v e : R, u*u=1 ∧ v*v=1 ∧ e*e=e ∧
      u*v=v*u ∧ u*e=e*u ∧ v*e=e*v ∧ (x=u+v+e ∨ x=u+v-e)) :
    ∀ x : R, x*x*x=x := by
  intro x
  obtain ⟨u,v,e,hu,hv,he,huv,hue,hve,hx⟩ := h x
  have cu : Commute u v := huv
  have ce : Commute (u+v) e := (show Commute u e from hue).add_left (show Commute v e from hve)
  have hUV : (u+v)^3=u+v := by
    rw [cu.add_pow]
    norm_num [Finset.sum_range_succ, pow_succ, hu,hv, mul_assoc]
    rw [h3]; simp [add_comm]
  rcases hx with rfl|rfl
  · have he3 : e^3=e := by rw [pow_succ,pow_two,he,he]
    have hh : (u+v+e)^3=u+v+e := by
      rw [ce.add_pow]
      norm_num [Finset.sum_range_succ, hUV, he3]
      rw [h3]; simp [add_comm]
    simpa only [pow_succ,pow_zero,one_mul] using hh
  · have he3 : (-e)^3= -e := by rw [neg_pow]; norm_num [pow_succ,pow_two,he]
    have hh : (u+v+-e)^3=u+v+-e := by
      rw [ce.neg_right.add_pow]
      norm_num [Finset.sum_range_succ,hUV,he3]
      rw [h3]; simp [add_comm]
    simpa only [pow_succ,pow_zero,one_mul,sub_eq_add_neg] using hh
#print axioms tripotent
end LeanMathProofs.Range1251_1300.N1272

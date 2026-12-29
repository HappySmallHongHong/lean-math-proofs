import Mathlib
namespace LeanMathProofs.Range1451_1500.N1467
open scoped BigOperators
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
-- Each column is the incidence vector of an edge with two distinct endpoints.
def bit (a b : E → V) (e : E) (i : V) : ℝ := if i=a e ∨ i=b e then 1 else 0
noncomputable def ham (a b : E → V) (i j : V) : ℝ :=
  ∑ e, (bit a b e i-bit a b e j)^2
omit [Fintype E] in
theorem col_sum (a b : E → V) (h : ∀ e, a e≠b e) (e : E) :
    (∑ i,bit a b e i)=2 := by
  have he : ∀ i, bit a b e i = (if i=a e then 1 else 0)+(if i=b e then 1 else 0) := by
    intro i
    by_cases ha : i=a e
    · by_cases hb : i=b e
      · exact (h e (ha.symm.trans hb)).elim
      · simp [bit,ha,hb,h e,Ne.symm (h e)]
    · by_cases hb : i=b e <;> simp [bit,ha,hb,h e,Ne.symm (h e)]
  simp_rw [he,Finset.sum_add_distrib]
  norm_num
omit [Fintype V] [Fintype E] in
theorem col_sq (a b : E → V) (e : E) (i : V) :
    (bit a b e i)^2=bit a b e i := by unfold bit;split <;> norm_num
theorem doubled_index (a b : E → V) (h : ∀ e,a e≠b e) :
    (∑ i : V, ∑ j : V,ham a b i j) =
      4*(Fintype.card E : ℝ)*((Fintype.card V : ℝ)-2) := by
  classical
  unfold ham
  calc
    _ = ∑ e : E, ∑ i : V, ∑ j : V, (bit a b e i-bit a b e j)^2 := by
      calc
        _ = ∑ i : V, ∑ e : E, ∑ j : V, (bit a b e i-bit a b e j)^2 := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_comm]
        _ = _ := by rw [Finset.sum_comm]
    _ = ∑ _e : E, 4*((Fintype.card V:ℝ)-2) := by
      apply Finset.sum_congr rfl
      intro e _
      have hh (i j : V) : (bit a b e i-bit a b e j)^2 =
          bit a b e i+bit a b e j-2*bit a b e i*bit a b e j := by
        calc
          _ = (bit a b e i)^2 + (bit a b e j)^2 - 2*bit a b e i*bit a b e j := by ring
          _ = _ := by rw [col_sq,col_sq]
      have hi (i : V) : (∑ j : V, (bit a b e i-bit a b e j)^2) =
          (Fintype.card V:ℝ)*bit a b e i+2-4*bit a b e i := by
        simp_rw [hh,Finset.sum_sub_distrib,Finset.sum_add_distrib]
        rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,← Finset.mul_sum,col_sum a b h e]
        ring
      simp_rw [hi,Finset.sum_sub_distrib,Finset.sum_add_distrib]
      rw [← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,← Finset.mul_sum,col_sum a b h e]
      ring
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ];ring
#print axioms col_sum
#print axioms col_sq
#print axioms doubled_index
end LeanMathProofs.Range1451_1500.N1467

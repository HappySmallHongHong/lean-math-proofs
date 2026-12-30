import Mathlib

/- RichmanSampleEntropyBinary — PhysioNet author sample entropy estimator and conditional matching definition
Pure abstract finite binary sequences, aligned extendable pair starts and nested match counts, nonnegative entropy and zero characterization, equal histogram witness with strict entropy difference; no clinical inference.
https://physionet.org/content/sampen/1.0.0/ -/
namespace LeanMathProofs.Range1951_2000.N1956
def pairs := (Finset.univ : Finset (Fin 4 × Fin 4)).filter fun p => p.1 < p.2
def B (x : Fin 5 → Bool) := (pairs.filter fun p => x (Fin.castLE (by decide) p.1)=x (Fin.castLE (by decide) p.2)).card
def A (x : Fin 5 → Bool) := (pairs.filter fun p => x (Fin.castLE (by decide) p.1)=x (Fin.castLE (by decide) p.2) ∧ x p.1.succ=x p.2.succ).card
theorem nested_count (x : Fin 5 → Bool) : A x ≤ B x := by
  unfold A B
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter] at *
  exact ⟨hp.1,hp.2.1⟩
noncomputable def S (a b : ℝ) := -Real.log (a/b)
theorem zero_bound (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    0 ≤ S a b ∧ (S a b=0 ↔ a=b) := by
  have hb : 0 < b := ha.trans_le hab
  have hr : 0 < a/b := div_pos ha hb
  have hle : a/b ≤ 1 := (div_le_iff₀ hb).2 (by simpa using hab)
  unfold S
  constructor
  · linarith [Real.log_nonpos hr.le hle]
  · rw [neg_eq_zero,Real.log_eq_zero]
    constructor
    · rintro (h|h|h)
      · linarith
      · exact (div_eq_one_iff_eq hb.ne').1 h
      · linarith
    · intro h
      exact Or.inr (Or.inl ((div_eq_one_iff_eq hb.ne').2 h))
theorem witness_counts :
    A ![false,false,false,false,true]=3 ∧ B ![false,false,false,false,true]=6 ∧
    A ![false,true,false,false,false]=1 ∧ B ![false,true,false,false,false]=3 := by decide
theorem strict_entropy : S 3 6 < S 1 3 := by
  unfold S
  have h := Real.log_lt_log (show 0 < (1:ℝ)/3 by norm_num) (show (1:ℝ)/3 < 3/6 by norm_num)
  linarith
#print axioms nested_count
#print axioms zero_bound
#print axioms witness_counts
#print axioms strict_entropy
end LeanMathProofs.Range1951_2000.N1956

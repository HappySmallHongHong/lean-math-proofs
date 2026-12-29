import Mathlib
namespace LeanMathProofs.Range1451_1500.N1463
open scoped BigOperators
variable {V E : Type*} [Fintype V]
variable (s : Finset E) (a b : E → V) (d : V → V → ℕ)

noncomputable def nearer (x y : V) : ℝ :=
  ((Finset.univ.filter fun z => d z x < d z y).card : ℝ)
noncomputable def spi : ℝ :=
  ∑ e ∈ s, ((nearer d (a e) (b e))^2 + (nearer d (b e) (a e))^2)
noncomputable def sz : ℝ :=
  ∑ e ∈ s, nearer d (a e) (b e) * nearer d (b e) (a e)

-- Exact square PI/Szeged edge-distance definitions; applies to finite
-- connected graph by taking one representative per edge and its distance.
theorem gap_identity :
    spi s a b d - 2 * sz s a b d =
      ∑ e ∈ s, (nearer d (a e) (b e) - nearer d (b e) (a e))^2 := by
  unfold spi sz
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  ring

theorem squarePI_ge_and_eq :
    2 * sz s a b d ≤ spi s a b d ∧
    (spi s a b d = 2 * sz s a b d ↔
      ∀ e ∈ s, nearer d (a e) (b e) = nearer d (b e) (a e)) := by
  have h := gap_identity s a b d
  have hnon : 0 ≤ ∑ e ∈ s, (nearer d (a e) (b e) - nearer d (b e) (a e))^2 :=
    Finset.sum_nonneg fun e _ => sq_nonneg _
  constructor
  · linarith
  · constructor
    · intro he
      rw [he, sub_self] at h
      have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun e _ => sq_nonneg
        (nearer d (a e) (b e) - nearer d (b e) (a e)))).mp h.symm
      intro e he'
      specialize hh e he'
      nlinarith
    · intro he
      have hz : (∑ e ∈ s, (nearer d (a e) (b e) - nearer d (b e) (a e))^2) = 0 :=
        Finset.sum_eq_zero fun e he' => by rw [he e he',sub_self]; norm_num
      linarith
#print axioms gap_identity
#print axioms squarePI_ge_and_eq
end LeanMathProofs.Range1451_1500.N1463

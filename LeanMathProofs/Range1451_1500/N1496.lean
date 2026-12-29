import Mathlib
/-! Gail–Simon qualitative interaction statistics, the SAS FREQ technical description p3209.
Source: https://documentation.sas.com/api/docsets/statug/15.2/content/freq.pdf?locale=en#page=167
Finite strata, standardized signed differences. Not asymptotic p-value claims. -/
namespace LeanMathProofs.Range1451_1500.N1496
open scoped BigOperators
noncomputable def plusQ {ι : Type*} (s : Finset ι) (d se : ι → ℝ) :=
  ∑ i ∈ s, if 0 < d i then (d i/se i)^2 else 0
noncomputable def minusQ {ι : Type*} (s : Finset ι) (d se : ι → ℝ) :=
  ∑ i ∈ s, if d i < 0 then (d i/se i)^2 else 0
noncomputable def q {ι : Type*} (s : Finset ι) (d se : ι → ℝ) := min (plusQ s d se) (minusQ s d se)
theorem sign_invariance {ι : Type*} (s : Finset ι) (d se : ι → ℝ) :
    q s (fun i => -d i) se = q s d se := by
  have E : plusQ s (fun i => -d i) se = minusQ s d se := by
    unfold plusQ minusQ
    apply Finset.sum_congr rfl
    intro i _
    simp [neg_div]
  have F : minusQ s (fun i => -d i) se = plusQ s d se := by
    unfold plusQ minusQ
    apply Finset.sum_congr rfl
    intro i _
    simp [neg_div]
  simp [q,E,F,min_comm]
theorem mixed_sign_positive {ι : Type*} (s : Finset ι) (d se : ι → ℝ)
    (hse : ∀ i ∈ s, 0 < se i) (hp : ∃ i ∈ s, 0 < d i) (hn : ∃ i ∈ s, d i < 0) :
    0 < q s d se := by
  apply lt_min
  · unfold plusQ
    obtain ⟨i,hi,hdi⟩ := hp
    have pos : 0 < (d i/se i)^2 := sq_pos_of_pos (div_pos hdi (hse i hi))
    have H := Finset.single_le_sum (f := fun j => if 0 < d j then (d j/se j)^2 else 0)
      (fun j _hj => by dsimp; split_ifs <;> positivity) hi
    simp [hdi] at H
    exact pos.trans_le H
  · unfold minusQ
    obtain ⟨i,hi,hdi⟩ := hn
    have pos : 0 < (d i/se i)^2 := sq_pos_of_ne_zero (div_ne_zero hdi.ne (hse i hi).ne')
    have H := Finset.single_le_sum (f := fun j => if d j < 0 then (d j/se j)^2 else 0)
      (fun j _hj => by dsimp; split_ifs <;> positivity) hi
    simp [hdi] at H
    exact pos.trans_le H
#print axioms sign_invariance
#print axioms mixed_sign_positive
end LeanMathProofs.Range1451_1500.N1496

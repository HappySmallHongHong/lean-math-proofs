import Mathlib
open BigOperators
namespace LeanMathProofs.Range1551_1600.N1570
theorem factorialMoment {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    ∑ i ∈ s, x i*(x i-1) = (∑ i ∈ s, (x i)^2) - (∑ i ∈ s, x i) := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi; ring
theorem pairBound {ι : Type*} (s : Finset ι) (x : ι → ℝ) (N : ℝ)
    (hx : ∀ i ∈ s, x i=0 ∨ 1≤x i) (hN : ∑ i ∈ s, x i=N) :
    0 ≤ ∑ i ∈ s, x i*(x i-1) ∧ ∑ i ∈ s, x i*(x i-1) ≤ N*(N-1) := by
  have hpos : ∀ i ∈ s, 0≤x i := by
    intro i hi; rcases hx i hi with h|h <;> linarith
  constructor
  · apply Finset.sum_nonneg
    intro i hi; rcases hx i hi with h|h
    · simp [h]
    · exact mul_nonneg (hpos i hi) (sub_nonneg.mpr h)
  · calc
      _ ≤ ∑ i ∈ s, x i*(N-1) := by
        apply Finset.sum_le_sum
        intro i hi
        have hiN := Finset.single_le_sum hpos hi
        rw [hN] at hiN
        exact mul_le_mul_of_nonneg_left (sub_le_sub_right hiN 1) (hpos i hi)
      _ = N*(N-1) := by rw [← Finset.sum_mul, hN]
noncomputable def dispersion {ι : Type*} (s : Finset ι) (x : ι → ℝ) (N : ℝ) :=
    (s.card:ℝ)*(∑ i ∈ s, x i*(x i-1))/(N*(N-1))
theorem dispersionBound {ι : Type*} (s : Finset ι) (x : ι → ℝ) (N : ℝ)
    (hx : ∀ i ∈ s, x i=0 ∨ 1≤x i) (hN : ∑ i ∈ s, x i=N) (h : 1<N) :
    0≤dispersion s x N ∧ dispersion s x N≤s.card := by
  have hp : 0<N*(N-1) := mul_pos (by linarith) (by linarith)
  obtain ⟨ha,hb⟩ := pairBound s x N hx hN
  unfold dispersion
  refine ⟨div_nonneg (mul_nonneg (by positivity) ha) hp.le, (div_le_iff₀ hp).mpr ?_⟩
  exact mul_le_mul_of_nonneg_left hb (by positivity)
theorem clumpedIndex {ι : Type*} [DecidableEq ι] (s : Finset ι) (k : ι) (hk : k∈s)
    (N : ℝ) (h : 1<N) :
    dispersion s (fun i => if i=k then N else 0) N = s.card := by
  unfold dispersion
  have hs : (∑ i∈s, (if i=k then N else 0)*((if i=k then N else 0)-1)) = N*(N-1) := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro i hi hne; simp [hne]
    · simp [hk]
  rw [hs]
  field_simp [show N≠0 by linarith,show N-1≠0 by linarith]

#print axioms factorialMoment
#print axioms pairBound
#print axioms dispersionBound
#print axioms clumpedIndex
end LeanMathProofs.Range1551_1600.N1570

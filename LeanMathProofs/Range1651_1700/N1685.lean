import Mathlib
namespace LeanMathProofs.Range1651_1700.N1685
noncomputable section
open scoped BigOperators
structure TwoCriteria where
  a : ℝ
  b : ℝ
  r : ℝ
  ha : 0<a
  hb : 0<b
  hr0 : -1≤r
  hr1 : r<1
def exampleModel : TwoCriteria := ⟨1,2,3/10,by norm_num,by norm_num,by norm_num,by norm_num⟩
def c1 (m : TwoCriteria) := m.a*((1-1)+(1-m.r))
def c2 (m : TwoCriteria) := m.b*((1-m.r)+(1-1))
def w1 (m : TwoCriteria) := c1 m/(c1 m+c2 m)
def w2 (m : TwoCriteria) := c2 m/(c1 m+c2 m)

theorem two_weights (m : TwoCriteria) :
    w1 m = m.a/(m.a+m.b) ∧ w2 m = m.b/(m.a+m.b) := by
  unfold w1 w2 c1 c2
  have hab : m.a+m.b≠0 := ne_of_gt (by linarith [m.ha,m.hb])
  have hr : 1-m.r≠0 := ne_of_gt (by linarith [m.hr1])
  have h : m.a*((1-1)+(1-m.r))+m.b*((1-m.r)+(1-1))=(m.a+m.b)*(1-m.r) := by ring
  rw [h]
  constructor <;> field_simp [hab,hr] <;> ring

theorem strict_weight_order (m : TwoCriteria) : w1 m < w2 m ↔ m.a < m.b := by
  rw [(two_weights m).1,(two_weights m).2]
  exact div_lt_div_iff_of_pos_right (by linarith [m.ha,m.hb])

theorem zero_conflict_total {ι : Type*} (s : Finset ι) (σ : ι → ℝ) (corr : ι → ι → ℝ)
    (hσ : ∀ i ∈ s,0 < σ i) (hr : ∀ i ∈ s, ∀ j ∈ s, corr i j ≤1) :
    (s.sum (fun i => σ i * s.sum (fun j => 1 - corr i j)))=0 ↔ ∀ (i : ι), i ∈ s → ∀ (j : ι), j ∈ s → corr i j = 1 := by
  constructor
  · intro hz i hi j hj
    have hnon : ∀ i ∈ s,0≤σ i*(s.sum (fun j => 1 - corr i j)) := by
      intro k hk
      exact mul_nonneg (hσ k hk).le (Finset.sum_nonneg (fun l hl => sub_nonneg.mpr (hr k hk l hl)))
    have hh := (Finset.sum_eq_zero_iff_of_nonneg hnon).mp hz i hi
    have h0 : (s.sum (fun j => 1 - corr i j))=0 := (mul_eq_zero.mp hh).resolve_left (ne_of_gt (hσ i hi))
    have hs := (Finset.sum_eq_zero_iff_of_nonneg (fun l hl => sub_nonneg.mpr (hr i hi l hl))).mp h0 j hj
    linarith
  · intro h
    apply Finset.sum_eq_zero
    intro i hi
    have hs : (s.sum (fun j => 1 - corr i j))=0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [h i hi j hj,sub_self]
    simp [hs]

#print axioms two_weights
#print axioms strict_weight_order
#print axioms zero_conflict_total
end
end LeanMathProofs.Range1651_1700.N1685

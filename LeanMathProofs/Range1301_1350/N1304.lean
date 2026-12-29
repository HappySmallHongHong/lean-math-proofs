import Mathlib.Tactic
/-! Eisenberg–Noe (2001), Systemic Risk in Financial Systems,
clearing vector fixed point. Two nodes with all liabilities owed
to the other, external assets e₁,e₂≥0 and nominal liabilities a,b≥0.
Positive aggregate external assets ensure uniqueness. -/
namespace LeanMathProofs.Range1301_1350.N1304
def Clearing (a b e₁ e₂ p q : ℝ) : Prop :=
  p=min a (e₁+q) ∧ q=min b (e₂+p)
noncomputable def pay1 (a b e₁ : ℝ) := min a (e₁+b)
noncomputable def pay2 (a b e₂ : ℝ) := min b (e₂+a)

theorem existence {a b e₁ e₂ : ℝ} (h₁ : 0≤e₁) (h₂ : 0≤e₂) :
    Clearing a b e₁ e₂ (pay1 a b e₁) (pay2 a b e₂) := by
  unfold Clearing pay1 pay2
  constructor
  · rcases le_total a (e₁+b) with h|h
    · rw [min_eq_left h]
      apply Eq.symm
      apply min_eq_left
      rcases le_total b (e₂+a) with h'|h'
      · rw [min_eq_left h']; linarith
      · rw [min_eq_right h']; linarith
    · rw [min_eq_right h, min_eq_left (by linarith : b≤e₂+a)]
      exact (min_eq_right h).symm
  · rcases le_total b (e₂+a) with h|h
    · rw [min_eq_left h]
      apply Eq.symm
      apply min_eq_left
      rcases le_total a (e₁+b) with h'|h'
      · rw [min_eq_left h']; linarith
      · rw [min_eq_right h']; linarith
    · rw [min_eq_right h,min_eq_left (by linarith : a≤e₁+b)]
      exact (min_eq_right h).symm

theorem uniqueness {a b e₁ e₂ p q : ℝ} (_h₁ : 0≤e₁) (_h₂ : 0≤e₂)
    (hp : 0<e₁+e₂) (hc : Clearing a b e₁ e₂ p q) :
    p=pay1 a b e₁ ∧ q=pay2 a b e₂ := by
  obtain ⟨hx,hy⟩ := hc
  unfold pay1 pay2
  rcases le_total a (e₁+q) with hA|hA
  · rw [min_eq_left hA] at hx
    rw [hx] at hy
    constructor
    · rw [hx]
      apply Eq.symm
      apply min_eq_left
      have hh := min_le_left b (e₂+a)
      linarith
    · exact hy
  · rcases le_total b (e₂+p) with hB|hB
    · rw [min_eq_left hB] at hy
      rw [hy] at hx
      constructor
      · exact hx
      · rw [hy]
        apply Eq.symm
        apply min_eq_left
        have hh := min_le_left a (e₁+b)
        linarith
    · rw [min_eq_right hA] at hx
      rw [min_eq_right hB] at hy
      linarith

theorem zero_assets_nonunique : Clearing 1 1 0 0 0 0 ∧ Clearing 1 1 0 0 1 1 := by
  norm_num [Clearing]

theorem positive_assets_model : Clearing 3 4 0 2 3 4 := by norm_num [Clearing]
#print axioms existence
#print axioms uniqueness
#print axioms zero_assets_nonunique
#print axioms positive_assets_model
end LeanMathProofs.Range1301_1350.N1304

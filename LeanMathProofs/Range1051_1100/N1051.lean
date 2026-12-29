import Mathlib.Tactic
/-! CMS COMC 2012 B1, official p.8.
https://cms.math.ca/wp-content/uploads/2024/06/comc2012-official-solutions-en.pdf#page=8
Measure time by number L of Alice laps; Bob has run Lt/60 laps.
Diametrically opposite starting positions imply signed relative lap count is half-integer.
First meeting when L=30: no positive earlier L meets. -/
namespace LeanMathProofs.Range1051_1100.N1051
def meets (t L:ℝ) : Prop := ∃ k:ℤ,L*(60-t)/60=(k:ℝ)+1/2
def firstAt30 (t:ℝ) : Prop :=
    0<t ∧ meets t 30 ∧ ∀ L:ℝ,0<L → L<30 → ¬meets t L
theorem classification (t:ℝ) : firstAt30 t ↔ t=59 ∨ t=61 := by
  constructor
  · rintro ⟨ht,⟨k,hk⟩,hfirst⟩
    have he : t=59-2*(k:ℝ) := by linarith
    by_cases h0:k=0
    · left; simp [h0] at he; exact he
    by_cases h1:k= -1
    · right; rw [h1] at he; norm_num at he; exact he
    have cases : 1≤k ∨ k≤ -2 := by omega
    rcases cases with hp|hn
    · have hr : (1:ℝ)≤k := by exact_mod_cast hp
      have hd : 3≤60-t := by linarith
      have hL : 0<30/(60-t) := by positivity
      have hL' : 30/(60-t)<30 := (div_lt_iff₀ (by linarith)).2 (by linarith)
      exfalso
      apply hfirst _ hL hL'
      refine ⟨0,?_⟩
      field_simp
      ring
    · have hr : (k:ℝ)≤ -2 := by exact_mod_cast hn
      have hd : 3≤t-60 := by linarith
      have hL : 0<30/(t-60) := by positivity
      have hL' : 30/(t-60)<30 := (div_lt_iff₀ (by linarith)).2 (by linarith)
      exfalso
      apply hfirst _ hL hL'
      refine ⟨-1,?_⟩
      field_simp
      ring
  · rintro (rfl|rfl)
    · refine ⟨by norm_num,⟨0,by norm_num⟩,?_⟩
      intro L hL hL' ⟨k,hk⟩
      have hk1 : (-(1:ℝ))<(k:ℝ) := by linarith
      have hk2 : (k:ℝ)<0 := by linarith
      have h1 : (-1:ℤ)<k := by exact_mod_cast hk1
      have h2 : k<0 := by exact_mod_cast hk2
      omega
    · refine ⟨by norm_num,⟨-1,by norm_num⟩,?_⟩
      intro L hL hL' ⟨k,hk⟩
      have hk1 : (-(1:ℝ))<(k:ℝ) := by linarith
      have hk2 : (k:ℝ)<0 := by linarith
      have h1 : (-1:ℤ)<k := by exact_mod_cast hk1
      have h2 : k<0 := by exact_mod_cast hk2
      omega
#print axioms classification
end LeanMathProofs.Range1051_1100.N1051

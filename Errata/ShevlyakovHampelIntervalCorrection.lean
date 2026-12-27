import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
/-!
Shevlyakov et al., Redescending M-estimators, JSPI138 (2008) 2906–2917,
p.2908, displayed three-part Hampel score immediately after Eq.(8).
https://www.sciencedirect.com/science/article/pii/S0378375807004120
https://www.geocities.ws/gshevlyakov/Georgy_Shevlyakov_selected_publications_1997-2008/2008_Redescending_M_Estimators_JSPI.pdf#page=4
Both plateau and descending branch printed on a≤|x|≤b. Positive-residual
counterexample; the corrected third interval is b≤|x|≤r. Scope is this
display only, not the paper's downstream model/results.
-/
namespace ShevlyakovHampelIntervalCorrection
def PrintedPositiveGraph (a b r x y : ℝ) : Prop :=
  (0≤x ∧ x≤a ∧ y=x) ∨
  (a≤x ∧ x≤b ∧ y=a) ∨
  (a≤x ∧ x≤b ∧ y=a*(r-x)/(r-b)) ∨
  (r≤x ∧ y=0)
def CorrectedPositiveGraph (a b r x y : ℝ) : Prop :=
  (0≤x ∧ x≤a ∧ y=x) ∨
  (a≤x ∧ x≤b ∧ y=a) ∨
  (b≤x ∧ x≤r ∧ y=a*(r-x)/(r-b)) ∨
  (r≤x ∧ y=0)
theorem printedNotSingleValued :
    PrintedPositiveGraph 1 2 4 (3/2) 1 ∧
    PrintedPositiveGraph 1 2 4 (3/2) (5/4) ∧ (1:ℝ)≠5/4 := by
  norm_num [PrintedPositiveGraph]
theorem printedMissingInterval :
    ¬ ∃ y, PrintedPositiveGraph 1 2 4 3 y := by
  rintro ⟨y,h⟩
  norm_num [PrintedPositiveGraph] at h
theorem correctedUnique (a b r x : ℝ) (_ha:0<a) (hab:a≤b) (hbr:b<r) (hx:0≤x) :
    ∃! y, CorrectedPositiveGraph a b r x y := by
  by_cases hxa : x≤a
  · refine ⟨x,Or.inl ⟨hx,hxa,rfl⟩,?_⟩
    intro y hy
    rcases hy with h|h|h|h
    · exact h.2.2
    · linarith [h.1,h.2.2]
    · have hxb : x=b := by linarith [h.1]
      rw [h.2.2,hxb,mul_div_cancel_right₀ _ (sub_ne_zero.mpr hbr.ne')]
      linarith
    · exfalso; linarith [h.1]
  · by_cases hxb : x≤b
    · refine ⟨a,Or.inr (Or.inl ⟨le_of_not_ge hxa,hxb,rfl⟩),?_⟩
      intro y hy
      rcases hy with h|h|h|h
      · exact False.elim (hxa h.2.1)
      · exact h.2.2
      · have he:x=b := by linarith [h.1]
        rw [h.2.2,he,mul_div_cancel_right₀ _ (sub_ne_zero.mpr hbr.ne')]
      · exfalso; linarith [h.1]
    · by_cases hxr:x≤r
      · refine ⟨a*(r-x)/(r-b),Or.inr (Or.inr (Or.inl ⟨le_of_not_ge hxb,hxr,rfl⟩)),?_⟩
        intro y hy
        rcases hy with h|h|h|h
        · exact False.elim (hxa h.2.1)
        · exact False.elim (hxb h.2.1)
        · exact h.2.2
        · have he:x=r := by linarith [h.1]
          simp [he,h.2]
      · refine ⟨0,Or.inr (Or.inr (Or.inr ⟨le_of_not_ge hxr,rfl⟩)),?_⟩
        intro y hy
        rcases hy with h|h|h|h
        · exact False.elim (hxa h.2.1)
        · exact False.elim (hxb h.2.1)
        · exact False.elim (hxr h.2.1)
        · exact h.2
#print axioms printedNotSingleValued
#print axioms printedMissingInterval
#print axioms correctedUnique
end ShevlyakovHampelIntervalCorrection

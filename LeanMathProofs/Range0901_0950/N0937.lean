import Mathlib.Tactic
/-! CMS COMC 2023 B2, official solutions p.6.
https://cms.math.ca/wp-content/uploads/2024/01/comc2023-official-solutions-en.pdf#page=6
Only the 26 exercising days are represented; other days have zero exercise.
The 24 days at least 40 minutes include the four exactly 120 minute days. -/
namespace LeanMathProofs.Range0901_0950.N0937
open scoped BigOperators
open Finset
def feasible (m : Fin 26 → ℕ) : Prop :=
    (∀ i, 20 ≤ m i ∧ m i ≤ 120) ∧
    (univ.filter (fun i => 40≤m i)).card=24 ∧
    (univ.filter (fun i => m i=120)).card=4
def witness (i : Fin 26) : ℕ := if i.val<4 then 120 else if i.val<24 then 40 else 20
theorem lower (m : Fin 26 → ℕ) (h : feasible m) : 1320 ≤ ∑ i,m i := by
  have hpt (i : Fin 26) : 20 + (if 40≤m i then 20 else 0) + (if m i=120 then 80 else 0) ≤ m i := by
    have hh := h.1 i
    split_ifs <;> omega
  have hsum := sum_le_sum (s:=univ) (fun i _ => hpt i)
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have h1 : (∑ i : Fin 26, if 40≤m i then 20 else 0) = 480 := by
    rw [←sum_filter]; simp [h.2.1]
  have h2 : (∑ i : Fin 26, if m i=120 then 80 else 0) = 320 := by
    rw [←sum_filter]; simp [h.2.2]
  rw [h1,h2] at hsum
  omega
theorem attained : feasible witness ∧ (∑ i,witness i)=1320 := by
  unfold feasible witness
  decide
theorem minimum : (∀ m, feasible m → 1320 ≤ ∑ i,m i) ∧
    ∃ m, feasible m ∧ (∑ i,m i)=1320 := ⟨lower,⟨witness,attained⟩⟩
noncomputable def feasibleReal (m : Fin 26 → ℝ) : Prop := by
  classical
  exact (∀ i, 20 ≤ m i ∧ m i ≤ 120) ∧
    (univ.filter (fun i => 40≤m i)).card=24 ∧
    (univ.filter (fun i => m i=120)).card=4

theorem lowerReal (m : Fin 26 → ℝ) (h : feasibleReal m) : 1320 ≤ ∑ i,m i := by
  classical
  unfold feasibleReal at h
  have hpt (i : Fin 26) : (20:ℝ) + (if 40≤m i then 20 else 0) + (if m i=120 then 80 else 0) ≤ m i := by
    have hh := h.1 i
    split_ifs <;> linarith
  have hsum := sum_le_sum (s:=univ) (fun i _ => hpt i)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  have h1 : (∑ i : Fin 26, if 40≤m i then (20:ℝ) else 0) = 480 := by
    rw [←sum_filter]; simp [h.2.1]; norm_num
  have h2 : (∑ i : Fin 26, if m i=120 then (80:ℝ) else 0) = 320 := by
    rw [←sum_filter]; simp [h.2.2]; norm_num
  rw [h1,h2] at hsum
  norm_num at hsum
  linarith

theorem real_attainment : ∃ m : Fin 26 → ℝ, feasibleReal m ∧ (∑ i,m i)=1320 := by
  classical
  refine ⟨fun i => (witness i:ℝ),?_⟩
  unfold feasibleReal
  have hw := attained
  have h20 : ∀ i : Fin 26, 20 ≤ (witness i : ℝ) ∧ (witness i : ℝ) ≤ 120 := by
    intro i
    exact_mod_cast hw.1.1 i
  have h40 : (univ.filter (fun i : Fin 26 => (40:ℝ) ≤ (witness i:ℝ))) =
      univ.filter (fun i : Fin 26 => 40≤witness i) := by
    ext i
    simp
  have h120 : (univ.filter (fun i : Fin 26 => (witness i:ℝ)=120)) =
      univ.filter (fun i : Fin 26 => witness i=120) := by
    ext i
    simp only [mem_filter,mem_univ,true_and]
    exact_mod_cast Iff.rfl
  refine ⟨⟨h20,?_,?_⟩,?_⟩
  · rw [h40]; exact hw.1.2.1
  · rw [h120]; exact hw.1.2.2
  · change (∑ i : Fin 26, (witness i:ℝ))=1320
    exact_mod_cast hw.2
#print axioms lowerReal
#print axioms real_attainment
#print axioms minimum
end LeanMathProofs.Range0901_0950.N0937

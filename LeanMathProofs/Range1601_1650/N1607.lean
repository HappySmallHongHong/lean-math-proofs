import Mathlib

namespace LeanMathProofs.Range1601_1650.N1607

/- Shabani et al., EJGTA14(2) (2026), Proposition 2.1; support of a hop
Roman dominating function is hop-dominating, its weight cannot be smaller
than support size, and equality forces all vertices label 1. Relation D2
represents the graph's exact distance-two relation. -/

open Finset
variable {V : Type*} [Fintype V]

def roman (D2 : V → V → Prop) (f : V → Fin 3) : Prop :=
  ∀ v, f v = 0 → ∃ u, D2 v u ∧ f u = 2

def support (f : V → Fin 3) : Finset V := univ.filter (fun v => f v ≠ 0)

def hopDom (D2 : V → V → Prop) (S : Finset V) : Prop :=
  ∀ v, v ∉ S → ∃ u, D2 v u ∧ u ∈ S

def weight (f : V → Fin 3) : ℕ := ∑ v : V, (f v).val

def onesupport (f : V → Fin 3) (v : V) : ℕ := if f v = 0 then 0 else 1

theorem support_dominates (D2 : V → V → Prop) (f : V → Fin 3) (h : roman D2 f) :
    hopDom D2 (support f) := by
  intro v hv
  have hv0 : f v = 0 := by simpa [support] using hv
  obtain ⟨u, hdu, hu⟩ := h v hv0
  exact ⟨u, hdu, by simp [support, hu]⟩

private theorem support_as_sum (f : V → Fin 3) :
    (support f).card = ∑ v : V, onesupport f v := by
  classical
  rw [support, card_eq_sum_ones, sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases h : f x = 0 <;> simp [onesupport, h]

omit [Fintype V] in
private theorem one_le (f : V → Fin 3) (v : V) : onesupport f v ≤ (f v).val := by
  unfold onesupport
  by_cases h : f v = 0
  · simp [h]
  · have hn : (f v).val ≠ 0 := by
      intro hz
      apply h
      exact Fin.ext hz
    simp [h]
    omega

theorem support_weight_le (f : V → Fin 3) : (support f).card ≤ weight f := by
  rw [support_as_sum]
  exact sum_le_sum (fun v _ => one_le f v)

theorem equality_forces_ones (D2 : V → V → Prop) (f : V → Fin 3)
    (h : roman D2 f) (heq : (support f).card = weight f) :
    ∀ v, f v = 1 := by
  have hn2 : ∀ u, f u ≠ 2 := by
    intro u hu
    have hs : (∑ v : V, onesupport f v) < ∑ v : V, (f v).val := by
      apply sum_lt_sum (fun v _ => one_le f v)
      exact ⟨u, mem_univ _, by simp [onesupport, hu]⟩
    rw [support_as_sum, weight] at heq
    omega
  intro v
  have hn0 : f v ≠ 0 := by
    intro hv
    obtain ⟨u, _, hu⟩ := h v hv
    exact hn2 u hu
  have hv : (f v).val < 3 := (f v).isLt
  apply Fin.ext
  have h0 : (f v).val ≠ 0 := fun hz => hn0 (Fin.ext hz)
  have h2 : (f v).val ≠ 2 := fun hz => hn2 v (Fin.ext hz)
  omega

/-- Under explicitly attained minimum hypotheses, the source's full
comparison and equality criterion for the distance-two relation. -/
theorem minimum_comparison (D2 : V → V → Prop) (S : Finset V)
    (f : V → Fin 3) (hS : hopDom D2 S) (hf : roman D2 f)
    (hminS : ∀ T, hopDom D2 T → S.card ≤ T.card)
    (hminf : ∀ g, roman D2 g → weight f ≤ weight g)
    (hloop : ∀ v, ¬ D2 v v) :
    S.card ≤ weight f ∧ (S.card = weight f ↔ ∀ x y, ¬ D2 x y) := by
  classical
  have h1 := hminS _ (support_dominates D2 f hf)
  have h2 := support_weight_le f
  refine ⟨h1.trans h2, ?_⟩
  constructor
  · intro heq x y hxy
    have hone := equality_forces_ones D2 f hf (by omega)
    have hweight : weight f = Fintype.card V := by simp [weight, hone]
    have hne : y ≠ x := by intro e; subst y; exact hloop x hxy
    let T := (univ : Finset V).erase x
    have hT : hopDom D2 T := by
      intro z hz
      have hzx : z = x := by simpa [T] using hz
      subst z
      exact ⟨y, hxy, by simp [T, hne]⟩
    have hc := hminS T hT
    have hcard : T.card + 1 = Fintype.card V := by
      simpa only [T, card_univ] using Finset.card_erase_add_one (mem_univ x)
    omega
  · intro hempty
    have hall : S = univ := by
      ext x
      simp only [mem_univ, iff_true]
      by_cases hx : x ∈ S
      · exact hx
      · obtain ⟨u,hu,_⟩ := hS x hx
        exact False.elim (hempty x u hu)
    have hconst : roman D2 (fun _ => 1) := by
      intro v hv
      norm_num at hv
    have hh := hminf _ hconst
    have h3 : weight (fun _ : V => 1) = Fintype.card V := by simp [weight]
    simp [hall] at *
    omega

#print axioms minimum_comparison
#print axioms support_dominates
#print axioms support_weight_le
#print axioms equality_forces_ones
end LeanMathProofs.Range1601_1650.N1607

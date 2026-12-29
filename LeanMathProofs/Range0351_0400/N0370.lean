import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.Linarith

/- Phung and Huy, MIA 28 (2025) 59–72, Theorem 2.1, p.61,
https://doi.org/10.7153/mia-2025-28-04. Comparison of nested convex
increments for two strictly increasing convex functions. -/
namespace LeanMathProofs.Range0351_0400.N0370

open Set

private theorem slope_order (s : Set ℝ) (f : ℝ → ℝ) (hf : ConvexOn ℝ s f)
    {a b c d : ℝ} (ha:a∈s) (hb:b∈s) (hc:c∈s) (hd:d∈s)
    (hab:a<b) (hcd:c<d) (hac:a≤c) (hbd:b≤d) :
    (f b-f a)/(b-a) ≤ (f d-f c)/(d-c) := by
  have had : a<d := hab.trans_le hbd
  have h1 := hf.secant_mono ha hb hd hab.ne' had.ne' hbd
  have h2 := hf.secant_mono hd ha hc had.ne hcd.ne hac
  have h3 : (f d-f a)/(d-a) ≤ (f d-f c)/(d-c) := by
    calc
      _ = (f a-f d)/(a-d) := by rw [← neg_div_neg_eq]; ring_nf
      _ ≤ (f c-f d)/(c-d) := h2
      _ = _ := by rw [← neg_div_neg_eq]; ring_nf
  exact h1.trans h3

theorem forward (s : Set ℝ) (f g : ℝ → ℝ)
    (hf : ConvexOn ℝ s f) (hfm : StrictMonoOn f s)
    (hg : ConvexOn ℝ (f '' s) g) (hgm : StrictMonoOn g (f '' s))
    {a1 a2 b1 b2 : ℝ} (ha1:a1∈s) (ha2:a2∈s) (hb1:b1∈s) (hb2:b2∈s)
    (ha:a1<a2) (hb:b1<b2) (h1:a1≤b1) (h2:a2≤b2) :
    (f a2-f a1)/(f b2-f b1) ≤ (a2-a1)/(b2-b1) ∧
    (g (f a2)-g (f a1))/(g (f b2)-g (f b1)) ≤ (f a2-f a1)/(f b2-f b1) := by
  have A := hfm ha1 ha2 ha
  have B := hfm hb1 hb2 hb
  have ma1 : f a1 ∈ f '' s := ⟨a1,ha1,rfl⟩
  have ma2 : f a2 ∈ f '' s := ⟨a2,ha2,rfl⟩
  have mb1 : f b1 ∈ f '' s := ⟨b1,hb1,rfl⟩
  have mb2 : f b2 ∈ f '' s := ⟨b2,hb2,rfl⟩
  have C := hgm ma1 ma2 A
  have D := hgm mb1 mb2 B
  have u := slope_order s f hf ha1 ha2 hb1 hb2 ha hb h1 h2
  have v := slope_order (f '' s) g hg ma1 ma2 mb1 mb2 A B
    (hfm.monotoneOn ha1 hb1 h1) (hfm.monotoneOn ha2 hb2 h2)
  constructor
  · apply (div_le_div_iff₀ (sub_pos.mpr B) (sub_pos.mpr hb)).2
    have q := (div_le_div_iff₀ (sub_pos.mpr ha) (sub_pos.mpr hb)).1 u
    nlinarith
  · apply (div_le_div_iff₀ (sub_pos.mpr D) (sub_pos.mpr B)).2
    have q := (div_le_div_iff₀ (sub_pos.mpr A) (sub_pos.mpr B)).1 v
    nlinarith

theorem solution (s : Set ℝ) (f g : ℝ → ℝ)
    (hf : ConvexOn ℝ s f) (hfm : StrictMonoOn f s)
    (hg : ConvexOn ℝ (f '' s) g) (hgm : StrictMonoOn g (f '' s))
    {a1 a2 b1 b2 : ℝ} (ha1:a1∈s) (ha2:a2∈s) (hb1:b1∈s) (hb2:b2∈s)
    (ha:a1<a2) (hb:b1<b2) :
    ((a1≤b1 ∧ a2≤b2) →
      (f a2-f a1)/(f b2-f b1) ≤ (a2-a1)/(b2-b1) ∧
      (g (f a2)-g (f a1))/(g (f b2)-g (f b1)) ≤ (f a2-f a1)/(f b2-f b1)) ∧
    ((b1≤a1 ∧ b2≤a2) →
      (a2-a1)/(b2-b1) ≤ (f a2-f a1)/(f b2-f b1) ∧
      (f a2-f a1)/(f b2-f b1) ≤ (g (f a2)-g (f a1))/(g (f b2)-g (f b1))) := by
  constructor
  · intro h
    exact forward s f g hf hfm hg hgm ha1 ha2 hb1 hb2 ha hb h.1 h.2
  · intro h
    have H := forward s f g hf hfm hg hgm hb1 hb2 ha1 ha2 hb ha h.1 h.2
    have A := hfm ha1 ha2 ha
    have B := hfm hb1 hb2 hb
    have C := hgm (show f a1 ∈ f '' s from ⟨a1,ha1,rfl⟩) ⟨a2,ha2,rfl⟩ A
    have D := hgm (show f b1 ∈ f '' s from ⟨b1,hb1,rfl⟩) ⟨b2,hb2,rfl⟩ B
    constructor
    · apply (div_le_div_iff₀ (sub_pos.mpr hb) (sub_pos.mpr B)).2
      have q := (div_le_div_iff₀ (sub_pos.mpr A) (sub_pos.mpr ha)).1 H.1
      nlinarith
    · apply (div_le_div_iff₀ (sub_pos.mpr B) (sub_pos.mpr D)).2
      have q := (div_le_div_iff₀ (sub_pos.mpr C) (sub_pos.mpr A)).1 H.2
      nlinarith
#print axioms solution
end LeanMathProofs.Range0351_0400.N0370

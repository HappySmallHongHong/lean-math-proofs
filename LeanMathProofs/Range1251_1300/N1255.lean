import Mathlib.Tactic
/-! Lewontin, The interaction of selection and linkage I, Genetics
49 (1964), standardized D' definition for a 2×2 haplotype table.
p and q are marginal probabilities, x is joint frequency. All four
cell probabilities nonnegative; strictly interior margins. -/
namespace LeanMathProofs.Range1251_1300.N1255
def Valid (p q x : ℝ) : Prop :=
  0<p ∧ p<1 ∧ 0<q ∧ q<1 ∧ 0≤x ∧ x≤p ∧ x≤q ∧ 0≤1-p-q+x

noncomputable def D (p q x : ℝ) := x-p*q
noncomputable def dpos (p q : ℝ) := min (p*(1-q)) (q*(1-p))
noncomputable def dneg (p q : ℝ) := min (p*q) ((1-p)*(1-q))
noncomputable def prime (p q x : ℝ) :=
  if 0 ≤ D p q x then D p q x/dpos p q else D p q x/dneg p q

theorem unscaled_bounds {p q x : ℝ} (h : Valid p q x) :
    -(dneg p q) ≤ D p q x ∧ D p q x ≤ dpos p q := by
  rcases h with ⟨hp,hp',hq,hq',hx,hxp,hxq,hr⟩
  unfold D dpos dneg
  constructor
  · rw [neg_le_sub_iff_le_add]
    have hh : p*q-x ≤ min (p*q) ((1-p)*(1-q)) := by
      apply le_min <;> nlinarith
    linarith
  · apply le_min <;> nlinarith

theorem scaled_range {p q x : ℝ} (h : Valid p q x) :
    -1 ≤ prime p q x ∧ prime p q x ≤ 1 := by
  have hp := h.1
  have hp' := h.2.1
  have hq := h.2.2.1
  have hq' := h.2.2.2.1
  have hpden : 0<dpos p q := by
    unfold dpos; exact lt_min (mul_pos hp (sub_pos.mpr hq')) (mul_pos hq (sub_pos.mpr hp'))
  have hnden : 0<dneg p q := by
    unfold dneg; exact lt_min (mul_pos hp hq) (mul_pos (sub_pos.mpr hp') (sub_pos.mpr hq'))
  obtain ⟨hl,hu⟩ := unscaled_bounds h
  unfold prime
  split
  · constructor
    · linarith [div_nonneg (by assumption : 0≤D p q x) hpden.le]
    · apply (div_le_iff₀ hpden).2; linarith
  · constructor
    · apply (le_div_iff₀ hnden).2; linarith
    · apply (div_le_iff₀ hnden).2; linarith

theorem nontrivial_model : Valid (1/2) (1/2) (1/2) ∧
    prime (1/2) (1/2) (1/2)=1 ∧ prime (1/2) (1/2) 0 = -1 := by
  norm_num [Valid,prime,D,dpos,dneg]
#print axioms unscaled_bounds
#print axioms scaled_range
#print axioms nontrivial_model
end LeanMathProofs.Range1251_1300.N1255

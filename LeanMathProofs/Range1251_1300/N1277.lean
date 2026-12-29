import Mathlib.Tactic
/-! Mathematical properties of Fst between admixed populations and
their parental source populations, Theoretical Population Biology
(2011), definition of H=1-∑p_i², Fst=(Ht-Hs)/Ht.
Exact biallelic equally-weighted populations setting. -/
namespace LeanMathProofs.Range1251_1300.N1277
noncomputable def het (p : ℝ) := 2*p*(1-p)
noncomputable def ht (p q : ℝ) := het ((p+q)/2)
noncomputable def hs (p q : ℝ) := (het p+het q)/2
noncomputable def fst (p q : ℝ) := (ht p q-hs p q)/ht p q

theorem gap (p q : ℝ) : ht p q-hs p q=(p-q)^2/2 := by
  unfold ht hs het; ring

theorem range_and_zero {p q : ℝ} (hp : 0≤p) (hp' : p≤1)
    (hq : 0≤q) (hq' : q≤1) (h : 0<ht p q) :
    0≤fst p q ∧ fst p q≤1 ∧ (fst p q=0 ↔ p=q) := by
  have hpos : 0 ≤ hs p q := by
    unfold hs het
    exact div_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp) (sub_nonneg.mpr hp')) (mul_nonneg (mul_nonneg (by norm_num) hq) (sub_nonneg.mpr hq'))) (by norm_num)
  constructor
  · unfold fst; rw [gap]; positivity
  constructor
  · unfold fst; apply (div_le_iff₀ h).2; linarith
  · unfold fst; rw [gap]
    constructor
    · intro he
      rcases div_eq_zero_iff.mp he with hz|hz
      · nlinarith
      · exact False.elim (h.ne' hz)
    · intro he; rw [he]; simp

theorem nontrivial_model : fst 0 1=1 ∧ fst (1/2) (1/2)=0 := by
  norm_num [fst,ht,hs,het]
#print axioms gap
#print axioms range_and_zero
#print axioms nontrivial_model
end LeanMathProofs.Range1251_1300.N1277

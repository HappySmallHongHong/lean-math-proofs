import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/- S. Stević, Journal of Mathematical Inequalities 20(2), 613–627 (2026),
   DOI 10.7153/jmi-2026-20-37, Lemma 3 Eq. (18), p.617.
   Exact scope of positivity of the ratio introduced in Eq. (10).
   We do not assert that all the other claims in Lemma 3 are repaired. -/
namespace LeanMathProofs.Corrections.C0052
open Set
noncomputable section

def numer (β k t : ℝ) :=
  k*Real.log (1+t/(k+β)) - (k-1)*Real.log (1+t/(k-1+β))

def denom (β k t : ℝ) :=
  Real.log (1+t/(k-1+β)) - Real.log (1+t/(k+β))

def ratio (β k t : ℝ) := numer β k t / denom β k t

theorem denom_pos {β k t : ℝ} (hβ : -1<β) (hk : 2≤k) (ht : 0<t) :
    0<denom β k t := by
  have hA : 0<k-1+β := by linarith
  have hB : 0<k+β := by linarith
  have hh : t/(k+β)<t/(k-1+β) :=
    (div_lt_div_iff₀ hB hA).2 (by nlinarith)
  have hl := Real.log_lt_log (by positivity : 0<1+t/(k+β))
    (show 1+t/(k+β)<1+t/(k-1+β) by linarith)
  exact sub_pos.mpr hl

private theorem numer_deriv {β k t : ℝ} (hβ : -1<β) (hk : 2≤k) (ht : 0≤t) :
    HasDerivAt (numer β k)
      ((β+t)/((k+β+t)*(k-1+β+t))) t := by
  have hA : 0<k-1+β := by linarith
  have hB : 0<k+β := by linarith
  have hA' : 0<1+t/(k-1+β) := by positivity
  have hB' : 0<1+t/(k+β) := by positivity
  have D1 := ((hasDerivAt_id t).div_const (k+β)).const_add 1
  have D2 := ((hasDerivAt_id t).div_const (k-1+β)).const_add 1
  have H := ((D1.log hB'.ne').const_mul k).sub ((D2.log hA'.ne').const_mul (k-1))
  convert H using 1
  simp only [id_eq]
  field_simp [hA.ne',hB.ne',hA'.ne',hB'.ne',show k+β+t≠0 by linarith,show k-1+β+t≠0 by linarith]
  ring

private theorem numer_zero (β k : ℝ) : numer β k 0 = 0 := by simp [numer]

theorem positive_of_nonnegative {β k t : ℝ} (hβ : 0≤β) (hk : 2≤k) (ht : 0<t) :
    0<ratio β k t := by
  have hβ' : -1<β := by linarith
  have hm : StrictMonoOn (numer β k) (Icc (0:ℝ) t) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · intro s hs
      exact (numer_deriv hβ' hk hs.1).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(numer_deriv hβ' hk hs.1.le).deriv]
      apply div_pos (by linarith [hs.1])
      exact mul_pos (by linarith [hs.1]) (by linarith [hs.1])
  have H := hm (show (0:ℝ)∈Icc 0 t from ⟨le_rfl,ht.le⟩)
    (show t∈Icc 0 t from ⟨ht.le,le_rfl⟩) ht
  rw [numer_zero] at H
  exact div_pos H (denom_pos hβ' hk ht)

theorem negative_near_zero {β k t : ℝ} (hβ : -1<β) (hk : 2≤k)
    (ht : 0<t) (htβ : t≤ -β) : ratio β k t < 0 := by
  have hm : StrictAntiOn (numer β k) (Icc (0:ℝ) t) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · intro s hs
      exact (numer_deriv hβ hk hs.1).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(numer_deriv hβ hk hs.1.le).deriv]
      apply div_neg_of_neg_of_pos (by linarith [hs.2])
      exact mul_pos (by linarith [hs.1]) (by linarith [hs.1])
  have H := hm (show (0:ℝ)∈Icc 0 t from ⟨le_rfl,ht.le⟩)
    (show t∈Icc 0 t from ⟨ht.le,le_rfl⟩) ht
  rw [numer_zero] at H
  exact div_neg_of_neg_of_pos H (denom_pos hβ hk ht)

theorem all_positive_iff {β k : ℝ} (hβ : -1<β) (hk : 2≤k) :
    (∀ t>0, 0<ratio β k t) ↔ 0≤β := by
  constructor
  · intro H
    by_contra! hn
    have ht : 0< -β/2 := by linarith
    have hh := negative_near_zero hβ hk ht (by linarith)
    exact (not_lt_of_ge (H (-β/2) ht).le) hh
  · intro hb t ht
    exact positive_of_nonnegative hb hk ht

theorem counterexample : ratio (-(1:ℝ)/2) 2 (1/4) < 0 := by
  apply negative_near_zero <;> norm_num

#print axioms denom_pos
#print axioms positive_of_nonnegative
#print axioms negative_near_zero
#print axioms all_positive_iff
#print axioms counterexample
end
end LeanMathProofs.Corrections.C0052

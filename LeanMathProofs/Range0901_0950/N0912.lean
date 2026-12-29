import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-! Rosenbaum's sensitivity model for matched observational pairs: independent
pair treatment assignments with within-pair odds bounded by Γ≥1.
Primary source Rosenbaum (2012), Testing One Hypothesis Twice in Observational Studies,
https://faculty.wharton.upenn.edu/wp-content/uploads/2013/05/Rosenbaum_2012_Testing_One_1.pdf#page=5 .
We formalize the independent matched-pair case and the probability of all
positive signs. The upper and lower bounds are attained. This is not a
formalization of general p-values or a causal conclusion. -/
open BigOperators
namespace LeanMathProofs.Range0901_0950.N0912
variable {I : Type*} [Fintype I]

structure Sensitivity (I : Type*) where
  gamma : ℝ
  gammaOne : 1≤gamma
  p : I → ℝ
  positive : ∀ i, 0<p i
  lessOne : ∀ i, p i<1
  lowerOdds : ∀ i, 1/gamma≤p i/(1-p i)
  upperOdds : ∀ i, p i/(1-p i)≤gamma

omit [Fintype I] in
theorem bounds (S : Sensitivity I) (i : I) :
    1/(1+S.gamma) ≤ S.p i ∧ S.p i≤S.gamma/(1+S.gamma) := by
  have hg : 0<S.gamma := by linarith [S.gammaOne]
  have hg' : 0<1+S.gamma := by linarith
  have hp : 0<1-S.p i := sub_pos.mpr (S.lessOne i)
  have hl := (le_div_iff₀ hp).1 (S.lowerOdds i)
  have hu := (div_le_iff₀ hp).1 (S.upperOdds i)
  have hl' : 1-S.p i≤S.p i*S.gamma := by
    rw [div_mul_eq_mul_div] at hl
    have := (div_le_iff₀ hg).1 hl
    linarith
  exact ⟨(div_le_iff₀ hg').2 (by linarith), (le_div_iff₀ hg').2 (by linarith)⟩

noncomputable def allPositive (S : Sensitivity I) : ℝ := ∏ i, S.p i

theorem sharpBounds (S : Sensitivity I) :
    (1/(1+S.gamma))^(Fintype.card I) ≤ allPositive S ∧
    allPositive S≤(S.gamma/(1+S.gamma))^(Fintype.card I) := by
  have hg : 0<1+S.gamma := by linarith [S.gammaOne]
  constructor
  · unfold allPositive
    rw [←show (∏ _ : I, 1/(1+S.gamma)) = (1/(1+S.gamma))^Fintype.card I from by simp only [Finset.prod_const,Finset.card_univ]]
    exact Finset.prod_le_prod (fun _ _ => (one_div_pos.mpr hg).le)
      (fun i _ => (bounds S i).1)
  · unfold allPositive
    rw [←show (∏ _ : I, S.gamma/(1+S.gamma)) = (S.gamma/(1+S.gamma))^Fintype.card I from by simp only [Finset.prod_const,Finset.card_univ]]
    exact Finset.prod_le_prod (fun i _ => (S.positive i).le) (fun i _ => (bounds S i).2)

noncomputable def upperModel (g : ℝ) (hg : 1≤g) : Sensitivity I where
  gamma := g
  gammaOne := hg
  p _ := g/(1+g)
  positive := by intro i; exact div_pos (by linarith) (by linarith)
  lessOne := by intro i; exact (div_lt_iff₀ (by linarith)).2 (by linarith)
  lowerOdds := by
    intro i
    have hp : 0<1+g := by linarith
    have hc : 1-g/(1+g)=1/(1+g) := by field_simp
    rw [hc]
    have hq : (g/(1+g))/(1/(1+g))=g := by field_simp
    rw [hq]
    apply (div_le_iff₀ (by linarith : 0<g)).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hg) (show 0≤g+1 by linarith)]
  upperOdds := by
    intro i
    have hp : 0<1+g := by linarith
    have hc : 1-g/(1+g)=1/(1+g) := by field_simp
    rw [hc]
    field_simp

noncomputable def lowerModel (g : ℝ) (hg : 1≤g) : Sensitivity I where
  gamma := g
  gammaOne := hg
  p _ := 1/(1+g)
  positive := by intro i; exact one_div_pos.mpr (by linarith)
  lessOne := by intro i; exact (div_lt_iff₀ (by linarith)).2 (by linarith)
  lowerOdds := by
    intro i
    have hp : 0<1+g := by linarith
    have hz : 0<g := by linarith
    have hc : 1-1/(1+g)=g/(1+g) := by field_simp
    rw [hc]
    field_simp
  upperOdds := by
    intro i
    have hp : 0<1+g := by linarith
    have hz : 0<g := by linarith
    have hc : 1-1/(1+g)=g/(1+g) := by field_simp
    rw [hc]
    have hh : (1/(1+g))/(g/(1+g))=1/g := by field_simp
    rw [hh]
    apply (div_le_iff₀ hz).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hg) (show 0≤g+1 by linarith)]

theorem upperAttained (g : ℝ) (hg : 1≤g) :
    allPositive (upperModel (I:=I) g hg)=(g/(1+g))^Fintype.card I := by
  simp [allPositive,upperModel,div_pow]

theorem lowerAttained (g : ℝ) (hg : 1≤g) :
    allPositive (lowerModel (I:=I) g hg)=(1/(1+g))^Fintype.card I := by
  simp [allPositive,lowerModel]

theorem nontrivial : allPositive (lowerModel (I:=Fin 2) 2 (by norm_num))=1/9 ∧
    allPositive (upperModel (I:=Fin 2) 2 (by norm_num))=4/9 := by
  rw [lowerAttained,upperAttained]
  norm_num

#print axioms bounds
#print axioms sharpBounds
#print axioms upperModel
#print axioms lowerModel
#print axioms upperAttained
#print axioms lowerAttained
#print axioms nontrivial
end LeanMathProofs.Range0901_0950.N0912

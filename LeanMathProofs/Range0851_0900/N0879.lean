import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-! Gill and Grünwald, An Algorithmic and a Geometric Characterization of
Coarsening at Random, https://arxiv.org/abs/0811.0683 . Finite observations
are labeled distinct nonempty subsets. CAR probabilities of observation
are constant over all latent states in that subset. We show the resulting
likelihood factorization and preservation of total probability, and the
three observation, three state overlapping pair model. -/
open BigOperators
namespace LeanMathProofs.Range0851_0900.N0879
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
structure CAR (A B : Type*) [Fintype B] [DecidableEq A] where
  obs : B → Finset A
  nonempty : ∀ b, (obs b).Nonempty
  distinct : Function.Injective obs
  w : B → ℝ
  nonneg : ∀ b, 0 ≤ w b
  normalized : ∀ a, ∑ b : B, (if a ∈ obs b then w b else 0) = 1

def kernel (M : CAR A B) (a : A) (b : B) : ℝ := if a ∈ M.obs b then M.w b else 0

noncomputable def likelihood (M : CAR A B) (p : A → ℝ) (b : B) := ∑ a, p a * kernel M a b

theorem factor (M : CAR A B) (p : A → ℝ) (b : B) :
    likelihood M p b = M.w b * (∑ a : A, if a ∈ M.obs b then p a else 0) := by
  unfold likelihood
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : a ∈ M.obs b <;> simp [kernel,h,mul_comm]

theorem normalizedLikelihood (M : CAR A B) (p : A → ℝ) (hp : ∑ a, p a = 1) :
    ∑ b, likelihood M p b=1 := by
  unfold likelihood
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  change ∑ a, p a * (∑ b, if a ∈ M.obs b then M.w b else 0) = 1
  simp only [M.normalized,mul_one]
  exact hp

theorem posteriorCancellation (M : CAR A B) (p : A→ℝ) (a : A) (b : B)
    (ha : a ∈ M.obs b) (hw : M.w b ≠ 0) :
    p a * kernel M a b / likelihood M p b =
      p a / (∑ x : A, if x ∈ M.obs b then p x else 0) := by
  rw [factor]
  simp only [kernel,if_pos ha]
  rw [mul_comm (p a),mul_div_mul_left _ _ hw]

noncomputable def pairs : CAR (Fin 3) (Fin 3) where
  obs b := Finset.univ.erase b
  nonempty := by intro b; fin_cases b <;> decide
  distinct := by
    intro a b h
    by_contra hn
    have hh : a ∈ (Finset.univ.erase b : Finset (Fin 3)) := by
      simp [hn]
    change (Finset.univ.erase a : Finset (Fin 3)) = Finset.univ.erase b at h
    rw [←h] at hh
    simp at hh
  w _ := 1/2
  nonneg := by intro b; norm_num
  normalized := by
    intro a
    fin_cases a <;> norm_num [Fin.sum_univ_succ,Finset.mem_erase] <;> split <;> first | contradiction | norm_num
theorem modelNontrivial : pairs.obs 0 ≠ pairs.obs 1 ∧
    (2 : Fin 3) ∈ pairs.obs 0 ∧ (2 : Fin 3) ∈ pairs.obs 1 := by decide

#print axioms factor
#print axioms normalizedLikelihood
#print axioms posteriorCancellation
#print axioms pairs
#print axioms modelNontrivial
end LeanMathProofs.Range0851_0900.N0879

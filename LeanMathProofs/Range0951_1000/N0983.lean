import Mathlib.Algebra.BigOperators.RingEquiv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic
/- AlAhmadi, JMI20 (2026), Lemma 2.9 p875, Eq(2.3),
 DOI 10.7153/jmi-2026-20-52. Model conjugation by C as an involutive
 automorphism of the operator ring (conjugation is real-linear); unitary
 similarity by any ring equivalence. Full multi-index binomial polynomial. -/
namespace LeanMathProofs.Range0951_1000.N0983
open scoped BigOperators
variable {R:Type*} [Ring R]
def powers {d:ℕ} (W:Fin d→R) (α:Fin d→ℕ):R :=
  (List.ofFn (fun j=>W j ^ α j)).prod
def defect {d:ℕ} (C:R≃+*R) (W:Fin d→R) (β:Fin d→ℕ):R :=
  ∑ γ ∈ Fintype.piFinset (fun j=>Finset.range (β j+1)), (-1:R)^(∑ j,γ j) *
    (↑(∏ j, Nat.choose (β j) (γ j)):R)*C (powers W γ)*powers W γ
def toral {d:ℕ} (m:ℕ) (C:R≃+*R) (W:Fin d→R):Prop :=
  ∀ β:Fin d→ℕ, (∑ j, β j)=m → defect C W β=0
private theorem power_map {d:ℕ} (U:R≃+*R) (W:Fin d→R) (α:Fin d→ℕ) :
    powers (fun j=>U (W j)) α=U (powers W α) := by
  simp [powers,map_list_prod,List.map_ofFn,Function.comp_def]
theorem solution {d:ℕ} (C U:R≃+*R) (W:Fin d→R) (β:Fin d→ℕ) :
    defect ((U.symm.trans C).trans U) (fun j=>U (W j)) β=U (defect C W β) := by
  unfold defect
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro γ _
  rw [power_map]
  simp [map_mul,map_pow]
theorem toral_iff {d m:ℕ} (C U:R≃+*R) (W:Fin d→R) :
    toral m ((U.symm.trans C).trans U) (fun j=>U (W j)) ↔ toral m C W := by
  unfold toral
  constructor
  · intro H β hβ
    have h:=H β hβ
    rw [solution,←U.map_zero] at h
    exact U.injective h
  · intro H β hβ
    rw [solution,H β hβ,map_zero]
#print axioms solution
#print axioms toral_iff
end LeanMathProofs.Range0951_1000.N0983

import Mathlib.Data.Fin.Rev
import Mathlib.Tactic

/- Abdellaoui–Mebarki–Dahmani–Sarikaya (2024), Thms 7,8, p177.
For E₋, both the comparison premise and conclusion must be reversed. -/
namespace LeanMathProofs.Corrections.C0001
open scoped BigOperators
noncomputable section

def center (n : ℕ) : Fin (n+1) := ⟨n/2, by omega⟩

def avg {n : ℕ} (a : Fin (n+1) → ℝ) (i : Fin (n+1)) : ℝ :=
  (a i + a i.rev)/2

def Eminus {n : ℕ} (a : Fin (n+1) → ℝ) : Prop :=
  ∀ i, avg a 0 ≤ avg a i ∧ avg a i ≤ avg a (center n)

def weightSum {n : ℕ} (p : Fin (n+1) → ℝ) : ℝ := ∑ i, p i
def direct {n : ℕ} (a p : Fin (n+1) → ℝ) : ℝ := ∑ i, a i * p i
def cross {n : ℕ} (a p : Fin (n+1) → ℝ) : ℝ := ∑ i, a i * p i.rev

private theorem rev_sum {n : ℕ} (f : Fin (n+1) → ℝ) :
    (∑ i : Fin (n+1), f i.rev) = ∑ i, f i := by
  exact Equiv.sum_comp Fin.revPerm f

theorem paired_identity {n : ℕ} (a p : Fin (n+1) → ℝ) :
    (∑ i, avg a i * (p i + p i.rev)) = direct a p + cross a p := by
  have h1 : (∑ i, a i.rev * p i) = cross a p := by
    have h := rev_sum (fun i => a i * p i.rev)
    simpa [cross] using h
  have h2 : (∑ i : Fin (n+1), a i.rev * p i.rev) = direct a p := by
    exact rev_sum (fun i => a i * p i)
  unfold avg direct cross at *
  calc
    (∑ i : Fin (n+1), (a i + a i.rev)/2 * (p i + p i.rev)) =
       (∑ i : Fin (n+1), (a i*p i + a i*p i.rev + (a i.rev*p i + a i.rev*p i.rev))/2) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
    _ = _ := by
      rw [← Finset.sum_div]
      simp only [Finset.sum_add_distrib]
      rw [h1,h2]
      ring

theorem corrected_pair_bounds {n : ℕ} (a p : Fin (n+1) → ℝ)
    (ha : Eminus a) (hp : ∀ i, 0 ≤ p i + p i.rev) :
    2 * avg a 0 * weightSum p ≤ direct a p + cross a p ∧
      direct a p + cross a p ≤ 2 * avg a (center n) * weightSum p := by
  have hl : (∑ i : Fin (n+1), avg a 0 * (p i + p i.rev)) ≤
      ∑ i, avg a i * (p i + p i.rev) := by
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (ha i).1 (hp i)
  have hu : (∑ i : Fin (n+1), avg a i * (p i + p i.rev)) ≤
      ∑ i, avg a (center n) * (p i + p i.rev) := by
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (ha i).2 (hp i)
  rw [paired_identity] at hl hu
  rw [← Finset.mul_sum, Finset.sum_add_distrib, rev_sum] at hl
  rw [← Finset.mul_sum, Finset.sum_add_distrib, rev_sum] at hu
  unfold weightSum
  constructor <;> linarith

theorem corrected7 {n : ℕ} (a p : Fin (n+1) → ℝ) (ha : Eminus a)
    (hp : ∀ i, 0 ≤ p i + p i.rev) (hrev : cross a p ≤ direct a p) :
    avg a 0 * weightSum p ≤ direct a p := by
  linarith [(corrected_pair_bounds a p ha hp).1]

theorem corrected8 {n : ℕ} (a p : Fin (n+1) → ℝ) (ha : Eminus a)
    (hp : ∀ i, 0 ≤ p i + p i.rev) (hrev : direct a p ≤ cross a p) :
    direct a p ≤ avg a (center n) * weightSum p := by
  linarith [(corrected_pair_bounds a p ha hp).2]

def exampleA : Fin 2 → ℝ := ![0,2]
def exampleP7 : Fin 2 → ℝ := ![1,0]
def exampleP8 : Fin 2 → ℝ := ![0,1]

theorem printed7_counterexample :
    Eminus exampleA ∧ (∀ i, 0 ≤ exampleP7 i + exampleP7 i.rev) ∧
      direct exampleA exampleP7 ≤ cross exampleA exampleP7 ∧
      ¬ (avg exampleA 0 * weightSum exampleP7 ≤ direct exampleA exampleP7) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [avg,exampleA,center,Fin.rev]
  · intro i
    fin_cases i <;> norm_num [exampleP7,Fin.rev]
  · norm_num [direct,cross,exampleA,exampleP7,Fin.sum_univ_succ,Fin.rev]
  · norm_num [avg,weightSum,direct,exampleA,exampleP7,Fin.sum_univ_succ,Fin.rev]

theorem printed8_counterexample :
    Eminus exampleA ∧ (∀ i, 0 ≤ exampleP8 i + exampleP8 i.rev) ∧
      cross exampleA exampleP8 ≤ direct exampleA exampleP8 ∧
      ¬ (direct exampleA exampleP8 ≤ avg exampleA (center 1) * weightSum exampleP8) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact printed7_counterexample.1
  · intro i
    fin_cases i <;> norm_num [exampleP8,Fin.rev]
  · norm_num [direct,cross,exampleA,exampleP8,Fin.sum_univ_succ,Fin.rev]
  · norm_num [avg,weightSum,direct,exampleA,exampleP8,center,Fin.sum_univ_succ,Fin.rev]

#print axioms paired_identity
#print axioms corrected_pair_bounds
#print axioms corrected7
#print axioms corrected8
#print axioms printed7_counterexample
#print axioms printed8_counterexample
end
end LeanMathProofs.Corrections.C0001

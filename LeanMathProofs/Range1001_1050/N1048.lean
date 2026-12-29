import Mathlib.Tactic
/-! CMS COMC 2011 B4, official problem p.2.
https://cms.math.ca/wp-content/uploads/2024/06/comc2011-official-solutions-en.pdf#page=2
Actual two sets of correctly solved problems per student and actual table sums. -/
namespace LeanMathProofs.Range1001_1050.N1048
open Finset
open scoped BigOperators
def tableSum {n:ℕ} (S:Fin n→Finset (Fin 8)) (F:Fin n→Finset (Fin 4)) : ℕ :=
    ∑ j:Fin 8,∑ k:Fin 4,∑ i:Fin n,if j∈S i ∧ k∈F i then 1 else 0
theorem doubleCount {n:ℕ} (S:Fin n→Finset (Fin 8)) (F:Fin n→Finset (Fin 4)) :
    tableSum S F=∑ i:Fin n,(S i).card*(F i).card := by
  unfold tableSum
  calc
    (∑ j:Fin 8,∑ k:Fin 4,∑ i:Fin n,if j∈S i ∧ k∈F i then 1 else 0)
      =∑ j:Fin 8,∑ i:Fin n,∑ k:Fin 4,if j∈S i ∧ k∈F i then 1 else 0 := by
        apply sum_congr rfl
        intro j _
        rw [sum_comm]
    _=∑ i:Fin n,∑ j:Fin 8,∑ k:Fin 4,if j∈S i ∧ k∈F i then 1 else 0 := by rw [sum_comm]
    _=∑ i:Fin n,(S i).card*(F i).card := by
      apply sum_congr rfl
      intro i _
      have hs : (univ.filter fun j=>j∈S i)=S i := by ext j; simp
      have hf : (univ.filter fun k=>k∈F i)=F i := by ext k; simp
      have h (j:Fin 8) :
          (∑ k:Fin 4,if j∈S i ∧ k∈F i then (1:ℕ) else 0)=if j∈S i then (F i).card else 0 := by
        by_cases hj:j∈S i
        · simp [hj,←sum_filter,hf]
        · simp [hj]
      simp_rw [h]
      rw [←sum_filter,hs,sum_const,nsmul_eq_mul]
      simp
theorem answer {n:ℕ} (S:Fin n→Finset (Fin 8)) (F:Fin n→Finset (Fin 4))
    (hsol:∀ i,(S i).card+(F i).card=11) (hsum:tableSum S F=256) : n=10 := by
  rw [doubleCount] at hsum
  have hb (i:Fin n) : 24≤(S i).card*(F i).card ∧ (S i).card*(F i).card≤28 := by
    have hs : (S i).card≤8 := by simpa using card_le_univ (S i)
    have hf : (F i).card≤4 := by simpa using card_le_univ (F i)
    have hh:=hsol i
    have hcases : ((S i).card=8 ∧ (F i).card=3) ∨ ((S i).card=7 ∧ (F i).card=4) := by omega
    rcases hcases with ⟨h1,h2⟩|⟨h1,h2⟩ <;> norm_num [h1,h2]
  have hl : (∑ _i:Fin n,(24:ℕ))≤∑ i:Fin n,(S i).card*(F i).card :=
    sum_le_sum fun i _=>(hb i).1
  have hu : (∑ i:Fin n,(S i).card*(F i).card)≤∑ _i:Fin n,(28:ℕ) :=
    sum_le_sum fun i _=>(hb i).2
  simp [hsum] at hl hu
  omega
#print axioms doubleCount
#print axioms answer
end LeanMathProofs.Range1001_1050.N1048

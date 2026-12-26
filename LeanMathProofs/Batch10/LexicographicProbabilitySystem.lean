import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! Blume–Brandenburger–Dekel, Lexicographic Probabilities and Choice
Under Uncertainty, Def3.1, finite nonempty levels and finite states.
https://faculty.wcas.northwestern.edu/dekel/papers/Lexicographic%20Probabilities%20and%20Choice%20Under%20Uncertainty.pdf#page=7 .
A tuple of probability rows, comparing expected utility vectors
lexicographically. Prove common-mixture independence across all levels,
and give lexicographic secondary-priority witness. -/
namespace Batch10.LexicographicProbabilitySystem
open scoped BigOperators
structure LPS (S : Type) [Fintype S] (n : Nat) where
  positiveLevels : 0<n
  p : Fin n→S→ℝ
  nonneg : ∀ i s,0≤p i s
  total : ∀ i,∑ s,p i s=1
variable {S : Type} [Fintype S] {n : Nat} (P : LPS S n)
def utility (i : Fin n) (x : S→ℝ) := ∑ s,P.p i s*x s
def pref (x y : S→ℝ) :=
  ∀ i, (∀ j : Fin n,j<i→utility P j x=utility P j y) → utility P i x≤utility P i y
def mixture (t : ℝ) (x z : S→ℝ) (s : S) := t*x s+(1-t)*z s
theorem mixtureScore (i : Fin n) (x z : S→ℝ) (t : ℝ) :
    utility P i (mixture t x z)=t*utility P i x+(1-t)*utility P i z := by
  unfold utility mixture
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _; ring
theorem independence (x y z : S→ℝ) (t : ℝ) (ht : 0<t) :
    pref P (mixture t x z) (mixture t y z)↔pref P x y := by
  constructor
  · intro h i hi
    have hm : ∀ j : Fin n,j<i→utility P j (mixture t x z)=utility P j (mixture t y z) := by
      intro j hj; rw [mixtureScore,mixtureScore,hi j hj]
    have h0:=h i hm
    rw [mixtureScore,mixtureScore] at h0
    by_contra! hh
    have hh':t*utility P i y<t*utility P i x:=mul_lt_mul_of_pos_left hh ht
    linarith
  · intro h i hi
    have hm : ∀ j : Fin n,j<i→utility P j x=utility P j y := by
      intro j hj
      have hh:=hi j hj
      rw [mixtureScore,mixtureScore] at hh
      have he : t*utility P j x=t*utility P j y := by linarith
      exact mul_left_cancel₀ (ne_of_gt ht) he
    have h0:=h i hm
    rw [mixtureScore,mixtureScore]
    exact add_le_add_right (mul_le_mul_of_nonneg_left h0 (le_of_lt ht)) _
noncomputable def model : LPS Bool 2 where
  positiveLevels:=by decide
  p:=fun i s=>if (i.val=0∧s=true)∨(i.val=1∧s=false) then 1 else 0
  nonneg:=by intros; split <;> norm_num
  total:=by
    intro i
    have h : i.val=0∨i.val=1 := by omega
    rcases h with h|h <;> simp [h]
theorem secondaryWitness :
    pref model (fun _=>0) (fun b=>if b then 0 else 1) ∧
      ¬ pref model (fun b=>if b then 0 else 1) (fun _=>0) := by
  constructor
  · intro i _
    have hi : i.val=0∨i.val=1 := by omega
    rcases hi with h|h <;> simp [utility,model,h]
  · intro h
    have he : ∀ j : Fin 2,j<(1:Fin 2)→utility model j (fun b=>if b then 0 else 1)=utility model j (fun _=>0) := by
      intro j hj
      have hj' : j.val=0 := by omega
      simp [utility,model,hj']
    have hh:=h 1 he
    norm_num [utility,model] at hh
#print axioms secondaryWitness
#print axioms mixtureScore
#print axioms independence
#print axioms model
end Batch10.LexicographicProbabilitySystem

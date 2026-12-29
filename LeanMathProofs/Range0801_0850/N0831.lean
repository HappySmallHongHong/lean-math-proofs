import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! Long–Sethuraman–Xue, Equal-quantile rules in resource allocation
with uncertain needs, JET197 (2021), source parametric rule definition:
https://doi.org/10.1016/j.jet.2021.105350
Two agents with uniform needs on [0,c] and [0,d] (c,d>0); the sure need
is zero and the common satiation cap λ∈(0,1]. The chosen common quantile
α≤λ is maximal subject to feasibility, and assignments are cα,dα.
We derive the exact allocation and prove the two resource regimes and
strict-ranking implication, not the full behavioral characterization.
-/
namespace LeanMathProofs.Range0801_0850.N0831
structure Problem where
  c : ℝ
  d : ℝ
  E : ℝ
  cap : ℝ
  cPos : 0<c
  dPos : 0<d
  eNonneg : 0≤E
  capPos : 0<cap
  capBound : cap≤1

structure Allocation (P : Problem) where
  alpha : ℝ
  lower : 0≤alpha
  capBound : alpha≤P.cap
  feasible : P.c*alpha+P.d*alpha≤P.E
  maximal : ∀ t, 0≤t → t≤P.cap → P.c*t+P.d*t≤P.E → t≤alpha

def first {P : Problem} (A : Allocation P) : ℝ := P.c*A.alpha
def second {P : Problem} (A : Allocation P) : ℝ := P.d*A.alpha

theorem characterize (P : Problem) (A : Allocation P) :
    A.alpha = min P.cap (P.E/(P.c+P.d)) := by
  have hcd : 0<P.c+P.d := add_pos P.cPos P.dPos
  let t := min P.cap (P.E/(P.c+P.d))
  have ht0 : 0≤t := le_min P.capPos.le (div_nonneg P.eNonneg hcd.le)
  have ht1 : t≤P.cap := min_le_left _ _
  have ht2 : t≤P.E/(P.c+P.d) := min_le_right _ _
  have hf := (le_div_iff₀ hcd).mp ht2
  have he : P.c*t+P.d*t≤P.E := by
    rw [show P.c*t+P.d*t=t*(P.c+P.d) by ring]
    exact hf
  have ha := A.maximal t ht0 ht1 he
  have he' : A.alpha*(P.c+P.d)≤P.E := by
    rw [show A.alpha*(P.c+P.d)=P.c*A.alpha+P.d*A.alpha by ring]
    exact A.feasible
  exact le_antisymm (le_min A.capBound ((le_div_iff₀ hcd).mpr he')) ha

theorem fullUse (P : Problem) (A : Allocation P) (h : P.E≤P.cap*(P.c+P.d)) :
    first A+second A=P.E := by
  have hcd : 0<P.c+P.d := add_pos P.cPos P.dPos
  have he := (div_le_iff₀ hcd).mpr h
  have H := characterize P A
  rw [min_eq_right he] at H
  unfold first second
  rw [H]
  field_simp [hcd.ne']; ring

theorem capped (P : Problem) (A : Allocation P) (h : P.cap*(P.c+P.d)≤P.E) :
    A.alpha=P.cap := by
  have H := characterize P A
  rw [min_eq_left ((le_div_iff₀ (add_pos P.cPos P.dPos)).mpr h)] at H
  exact H

theorem strictRanking (P : Problem) (A : Allocation P) (h : P.d<P.c) (hy : 0<second A) :
    second A<first A := by
  have ha : 0<A.alpha := by
    rcases lt_or_eq_of_le A.lower with hp|he
    · exact hp
    · simp [second,← he] at hy
  exact mul_lt_mul_of_pos_right h ha

noncomputable def model (P : Problem) : Allocation P where
  alpha := min P.cap (P.E/(P.c+P.d))
  lower := le_min P.capPos.le (div_nonneg P.eNonneg (add_pos P.cPos P.dPos).le)
  capBound := min_le_left _ _
  feasible := by
    let t := min P.cap (P.E/(P.c+P.d))
    have ht : t≤P.E/(P.c+P.d) := min_le_right _ _
    have h := (le_div_iff₀ (add_pos P.cPos P.dPos)).mp ht
    change P.c*t+P.d*t≤P.E
    rwa [show P.c*t+P.d*t=t*(P.c+P.d) by ring]
  maximal := by
    intro t h0 h1 h2
    apply le_min h1
    apply (le_div_iff₀ (add_pos P.cPos P.dPos)).mpr
    rwa [show t*(P.c+P.d)=P.c*t+P.d*t by ring]

noncomputable def exampleProblem : Problem :=
  ⟨2,6,4,3/4,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩

theorem concrete : first (model exampleProblem)=1 ∧ second (model exampleProblem)=3 := by
  norm_num [first,second,model,exampleProblem,min_def]

#print axioms characterize
#print axioms fullUse
#print axioms capped
#print axioms strictRanking
#print axioms model
#print axioms concrete
end LeanMathProofs.Range0801_0850.N0831

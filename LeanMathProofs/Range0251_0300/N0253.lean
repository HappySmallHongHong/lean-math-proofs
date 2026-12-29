import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
/- Source: https://www.sciencedirect.com/science/article/abs/pii/S0096300314009254
Liu uncertain measure on the full event algebra: normality, duality,
countable subadditivity (ENNReal sum). Monotonicity is derived.
-/
namespace LeanMathProofs.Range0251_0300.N0253
open scoped ENNReal BigOperators
def co {α} (A : α→Prop) := fun x=>¬ A x
def u {α} {ι : Type} (A : ι→α→Prop) := fun x=>∃ i,A i x
structure UM (α : Type) where
  μ : (α→Prop)→ℝ≥0∞
  range : ∀ A,μ A≤1
  full : μ (fun _=>True)=1
  dual : ∀ A,μ A+μ (co A)=1
  subadd : ∀ {ι : Type} [Countable ι] (A : ι→α→Prop),μ (u A)≤∑' i,μ (A i)
theorem monotone {α} (M : UM α) (A B : α→Prop) (h : ∀ x,A x→B x) :
    M.μ A≤M.μ B := by
  classical
  let F : Fin 2→α→Prop := fun i=>if i=0 then B else co A
  have e : u F=(fun _=>True) := by
    funext x; apply propext
    constructor
    · intro; trivial
    · intro _
      by_cases ha : A x
      · exact ⟨0,by simpa [F] using h x ha⟩
      · exact ⟨1,by simpa [F,co] using ha⟩
  have hh:=M.subadd F
  rw [e,M.full,tsum_fintype,Fin.sum_univ_two] at hh
  simp [F] at hh
  have htop : M.μ (co A)≠⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (M.range _)
  apply ENNReal.le_of_add_le_add_right htop
  rw [M.dual A]
  exact hh
noncomputable def witness : UM Bool := by
  classical
  exact {
    μ := fun A=>if A true then 1 else 0
    range := by intro A; by_cases h:A true <;> simp [h]
    full := by simp
    dual := by intro A; by_cases h:A true <;> simp [co,h]
    subadd := by
      intro ι inst A
      by_cases h:u A true
      · obtain ⟨i,hi⟩:=h
        have ht:=ENNReal.le_tsum (f:=fun i=>if A i true then 1 else 0) i
        simpa [hi,show u A true from ⟨i,hi⟩] using ht
      · simp [h]
  }
#print axioms monotone
#print axioms witness
end LeanMathProofs.Range0251_0300.N0253

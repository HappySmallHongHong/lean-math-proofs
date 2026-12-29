import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
/-! Closed-interval Markov chains, lower and upper transition rows plus
stochastic implementation, Definition 2 of Maximizing entropy over Markov
processes, https://www.sciencedirect.com/science/article/pii/S2352220814000467 .
No assumed row feasibility. Every implementation forces feasibility, and
interval refinement preserves the implementation relation. -/
namespace LeanMathProofs.Range0501_0550.N0548
open scoped BigOperators
structure IMC (S : Type) [Fintype S] where
  start : S
  lo : S→S→ℝ
  hi : S→S→ℝ
  bounds : ∀ a b,0≤lo a b∧lo a b≤hi a b∧hi a b≤1
structure MC (S : Type) [Fintype S] where
  start : S
  p : S→S→ℝ
  nonneg : ∀ x y,0≤p x y
  stochastic : ∀ x,∑ y,p x y=1
variable {S : Type} [Fintype S]
def Implements (I : IMC S) (P : MC S) := I.start=P.start ∧ ∀ x y,I.lo x y≤P.p x y∧P.p x y≤I.hi x y
def Refines (I J : IMC S) := I.start=J.start ∧ ∀ x y,J.lo x y≤I.lo x y∧I.hi x y≤J.hi x y
theorem feasibleRows (I : IMC S) (P : MC S) (h : Implements I P) (x : S) :
    (∑ y,I.lo x y)≤1 ∧ 1≤∑ y,I.hi x y := by
  rw [←P.stochastic x]
  exact ⟨Finset.sum_le_sum (fun y _=>(h.2 x y).1),Finset.sum_le_sum (fun y _=>(h.2 x y).2)⟩
theorem implementationRefines (I J : IMC S) (P : MC S) (h : Refines I J) (k : Implements I P) :
    Implements J P := ⟨h.1.symm.trans k.1,fun a b=>⟨(h.2 a b).1.trans (k.2 a b).1,(k.2 a b).2.trans (h.2 a b).2⟩⟩
noncomputable def model : IMC Bool where
  start:=false
  lo:=fun _ _=>0
  hi:=fun _ _=>1
  bounds:=fun _ _=>⟨le_rfl,zero_le_one,le_rfl⟩
noncomputable def implementation : MC Bool where
  start:=false
  p:=fun x y=>if x=y then 1 else 0
  nonneg:=by intros; split <;> norm_num
  stochastic:=by intro x; cases x <;> simp
theorem witness : Implements model implementation := by
  constructor
  · rfl
  · intros; change 0≤ite _ _ _ ∧ ite _ _ _≤1; split <;> norm_num
#print axioms feasibleRows
#print axioms implementationRefines
#print axioms model
#print axioms witness
end LeanMathProofs.Range0501_0550.N0548

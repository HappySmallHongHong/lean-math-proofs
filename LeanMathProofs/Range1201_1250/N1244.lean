import Mathlib.Tactic
/-! Cahit, Cordial graphs: a weaker version of graceful and harmonious
graphs, Ars Combinatoria 23 (1987), pp.201–207. Binary vertex labels,
edge label = absolute difference (xor), both label counts balanced
to within 1. Cycle specialization, one edge i→i+1 modulo n. -/
namespace LeanMathProofs.Range1201_1250.N1244
open Finset
def bit (b : Bool) : ℕ := if b then 1 else 0
def vertices {n : ℕ} (f : Fin n → Bool) : ℕ := ∑ i, bit (f i)
def edges {n : ℕ} [NeZero n] (f : Fin n → Bool) : ℕ := ∑ i, bit (xor (f i) (f (i+1)))
def Balanced (n k : ℕ) : Prop := k≤n ∧ n≤2*k+1 ∧ 2*k≤n+1
def Cordial {n : ℕ} [NeZero n] (f : Fin n → Bool) : Prop :=
  Balanced n (vertices f) ∧ Balanced n (edges f)

instance {n : ℕ} [NeZero n] (f : Fin n → Bool) : Decidable (Cordial f) := by
  unfold Cordial Balanced; infer_instance

theorem six_cycle_not_cordial : ∀ f : Fin 6 → Bool, ¬ Cordial f := by decide
theorem four_cycle_model : Cordial (fun i : Fin 4 => i.val < 2) := by decide
theorem three_cycle_model : Cordial (fun i : Fin 3 => i.val < 2) := by decide
#print axioms six_cycle_not_cordial
#print axioms four_cycle_model
#print axioms three_cycle_model
end LeanMathProofs.Range1201_1250.N1244

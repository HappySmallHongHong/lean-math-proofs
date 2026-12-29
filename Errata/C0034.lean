import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/- Mahajne–Volij, BGU Discussion Paper 20-15 (2020),
Example 1 p3 and Claim 1 equation (1) p4. Exact finite corrections. -/
namespace LeanMathProofs.Corrections.C0034

def median (K : ℕ) : ℕ := (K+1)/2

def printedTail (K : ℕ) : Finset ℕ := Finset.Icc (median K) K

def correctedTail (K : ℕ) : Finset ℕ := Finset.Icc (K-median K+1) K

theorem printed_tail_even (k : ℕ) (hk : 0 < k) :
    (printedTail (2*k)).card = k+1 ∧ median (2*k) = k := by
  unfold printedTail median
  rw [Nat.card_Icc]
  omega

theorem corrected_cardinality (K : ℕ) :
    (correctedTail K).card = median K := by
  unfold correctedTail median
  rw [Nat.card_Icc]
  omega

theorem corrected_proper (K : ℕ) (hK : 1 < K) :
    0 < (correctedTail K).card ∧ (correctedTail K).card < K := by
  rw [corrected_cardinality]
  unfold median
  omega

/-- Labels 0,1,2 are ranked most to least preferred. -/
def choose (A : Finset (Fin 3)) : Finset (Fin 3) :=
  A.filter (fun x => (A.filter (fun y => y < x)).card < median A.card)

def pairWarp (A B : Finset (Fin 3)) : Prop :=
  ∀ x y : Fin 3, x∈A → x∈B → y∈A → y∈B →
    x∈choose A → y∈choose B → x∈choose B

def printedA : Finset (Fin 3) := {0,1,2}
def printedB : Finset (Fin 3) := {1,2}
def fixedB : Finset (Fin 3) := {0,1}

theorem printed_example_not_violation :
    choose printedA = {0,1} ∧ choose printedB = {1} ∧
    pairWarp printedA printedB ∧ pairWarp printedB printedA := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  all_goals
    unfold pairWarp
    intro x y
    fin_cases x <;> fin_cases y <;> decide

theorem repaired_example_violation :
    choose printedA = {0,1} ∧ choose fixedB = {0} ∧
      ¬ pairWarp printedA fixedB := by unfold pairWarp; decide

theorem exact_median_model :
    ∀ A : Finset (Fin 3), (choose A).card = median A.card ∧ choose A ⊆ A := by decide

#print axioms printed_tail_even
#print axioms corrected_cardinality
#print axioms corrected_proper
#print axioms printed_example_not_violation
#print axioms repaired_example_violation
#print axioms exact_median_model
end LeanMathProofs.Corrections.C0034

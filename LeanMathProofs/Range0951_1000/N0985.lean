import Mathlib.Data.Int.Basic
import Mathlib.Tactic.NormNum
/-! Brandl and Peters, An axiomatic characterization of the Borda mean rule,
DOI 10.1007/s00355-018-1167-8, §2, §7. Dichotomy rule on signed Borda-score
vectors, arbitrary candidate type. Signed Borda scores of a weighted
tournament sum to zero; the rule is written directly on centered scores. -/
namespace LeanMathProofs.Range0951_1000.N0985

def outcomes {A : Type*} (s : A → ℤ) (approved : A → Bool) : Prop :=
  ∀ x, (0 < s x → approved x = true) ∧ (s x < 0 → approved x = false)

theorem noOpposedCommon {A : Type*} (s t : A → ℤ)
    (h : ∃ a, outcomes s a ∧ outcomes t a) (x : A) :
    ¬ (0 < s x ∧ t x < 0) ∧ ¬(s x < 0 ∧ 0 < t x) := by
  obtain ⟨a,ha,ht⟩ := h
  constructor
  · rintro ⟨p,q⟩
    have h1 := (ha x).1 p
    have h2 := (ht x).2 q
    rw [h1] at h2
    contradiction
  · rintro ⟨p,q⟩
    have h1 := (ht x).1 q
    have h2 := (ha x).2 p
    rw [h1] at h2
    contradiction

theorem reinforcement {A : Type*} (s t : A → ℤ) (a : A → Bool)
    (common : ∃ b, outcomes s b ∧ outcomes t b) :
    outcomes (fun x => s x+t x) a ↔ outcomes s a ∧ outcomes t a := by
  constructor
  · intro h
    constructor <;> intro x
    · have signs := noOpposedCommon s t common x
      constructor
      · intro p; apply (h x).1; change 0 < s x + t x; omega
      · intro p; apply (h x).2; change s x + t x < 0; omega
    · have signs := noOpposedCommon s t common x
      constructor
      · intro p; apply (h x).1; change 0 < s x + t x; omega
      · intro p; apply (h x).2; change s x + t x < 0; omega
  · rintro ⟨hs,ht⟩ x
    constructor
    · intro h
      change 0 < s x + t x at h
      by_cases p : 0 < s x
      · exact (hs x).1 p
      · exact (ht x).1 (by omega)
    · intro h
      change s x + t x < 0 at h
      by_cases p : s x < 0
      · exact (hs x).2 p
      · exact (ht x).2 (by omega)

inductive Candidate | good | neutral | bad

def sample : Candidate → ℤ
  | .good => 2 | .neutral => 0 | .bad => -2

def ballot (b : Bool) : Candidate → Bool
  | .good => true | .neutral => b | .bad => false

theorem bothTies (b : Bool) : outcomes sample (ballot b) := by
  intro x; cases x <;> simp [sample,ballot]

theorem unequalModels : ballot true ≠ ballot false := by
  intro h
  have k := congrFun h Candidate.neutral
  contradiction
#print axioms noOpposedCommon
#print axioms reinforcement
#print axioms bothTies
#print axioms unequalModels
end LeanMathProofs.Range0951_1000.N0985

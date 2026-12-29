import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum
/-!
# CIMC 2024 A6
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2025/2024CIMC.html
Eight uniformly labelled points on four opposite pairs induce a
uniform perfect matching of labels 1,...,8 (every matching has 4!·2⁴
label assignments). The list enumerates each matching once by matching
the first remaining label with each possible partner, then recursing on
the remaining labels. A favorable matching has a pair with one multiple
of 3 and the other multiple of 2; a number (6) may serve either role.
-/
namespace LeanMathProofs.Range0301_0350.N0342
def matchingLists : ℕ → List ℕ → List (List (ℕ×ℕ))
  | 0, rem => if rem.isEmpty then [[]] else []
  | _+1, [] => []
  | k+1, a::rem => rem.flatMap fun b =>
      (matchingLists k (rem.erase b)).map fun pairs => (a,b)::pairs

-- Canonical matching: choose the partner of the least remaining label
-- (the head of the ordered list), then match the remaining labels.
inductive CanonicalMatching : ℕ → List ℕ → List (ℕ×ℕ) → Prop
  | empty : CanonicalMatching 0 [] []
  | pair {k a b rem pairs} : b∈rem →
      CanonicalMatching k (rem.erase b) pairs →
      CanonicalMatching (k+1) (a::rem) ((a,b)::pairs)

theorem matching_spec (k : ℕ) (rem : List ℕ) (pairs : List (ℕ×ℕ)) :
    pairs∈matchingLists k rem ↔ CanonicalMatching k rem pairs := by
  induction k generalizing rem pairs with
  | zero =>
    cases rem with
    | nil =>
      simp [matchingLists]
      constructor
      · rintro rfl; exact CanonicalMatching.empty
      · intro h; cases h; rfl
    | cons a rem =>
      simp [matchingLists]
      intro h; cases h
  | succ k ih =>
    cases rem with
    | nil =>
      simp [matchingLists]
      intro h; cases h
    | cons a rem =>
      constructor
      · intro h
        simp only [matchingLists,List.mem_flatMap,List.mem_map] at h
        rcases h with ⟨b,hb,pairs',hp,he⟩
        subst pairs
        exact CanonicalMatching.pair hb ((ih _ _).mp hp)
      · intro h
        cases h with
        | pair hb hp =>
          simp only [matchingLists,List.mem_flatMap,List.mem_map]
          exact ⟨_,hb,_,(ih _ _).mpr hp,rfl⟩

def allMatchings : List (List (ℕ×ℕ)) := matchingLists 4 [1,2,3,4,5,6,7,8]
def qualifyingPair (p : ℕ×ℕ) : Bool :=
  decide ((p.1%3=0 ∧ p.2%2=0) ∨ (p.2%3=0 ∧ p.1%2=0))
def good : List (List (ℕ×ℕ)) := allMatchings.filter fun l => l.any qualifyingPair
set_option maxRecDepth 10000 in
theorem no_duplicate_matchings : allMatchings.Nodup := by decide
theorem sample_count : allMatchings.length=105 := by decide
theorem favorable_count : good.length=87 := by decide
theorem probability : (good.length:ℚ)/allMatchings.length=29/35 := by
  rw [sample_count,favorable_count]
  norm_num
#print axioms matching_spec
#print axioms no_duplicate_matchings
#print axioms sample_count
#print axioms favorable_count
#print axioms probability
end LeanMathProofs.Range0301_0350.N0342

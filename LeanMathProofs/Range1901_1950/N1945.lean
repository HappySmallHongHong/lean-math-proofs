import Mathlib

/- RichClubNonmonotoneCut — NetworkX rich_club_coefficient definition formula; normalized=False
Actual finite graph K2,3 and triangle-pendant adjacency retained degree cut counts and opposing raw rich-club density changes.
https://networkx.org/documentation/stable/reference/algorithms/generated/networkx.algorithms.richclub.rich_club_coefficient.html -/
namespace LeanMathProofs.Range1901_1950.N1945
def bic (i j : Fin 5) := (i.val < 2 ∧ 2 ≤ j.val) ∨ (j.val < 2 ∧ 2 ≤ i.val)
def pendant (i j : Fin 4) := i ≠ j ∧ ((i.val < 3 ∧ j.val < 3) ∨ (i.val=0 ∧ j.val=3) ∨ (i.val=3 ∧ j.val=0))
instance : DecidableRel bic := fun i j => by unfold bic; infer_instance
instance : DecidableRel pendant := fun i j => by unfold pendant; infer_instance
def deg {n : ℕ} (A : Fin n → Fin n → Prop) [DecidableRel A] (i : Fin n) :=
  (Finset.univ.filter (A i)).card
def retained {n : ℕ} (A : Fin n → Fin n → Prop) [DecidableRel A] (k : ℕ) :=
  Finset.univ.filter fun i => k < deg A i
def twiceEdges {n : ℕ} (A : Fin n → Fin n → Prop) [DecidableRel A] (k : ℕ) :=
  ∑ i ∈ retained A k, ((retained A k).filter (A i)).card
def phi (e n : ℕ) : ℚ := (e:ℚ)/((n:ℚ)*(n-1))
theorem counts : (retained bic 1).card=5 ∧ twiceEdges bic 1=12 ∧
    (retained bic 2).card=2 ∧ twiceEdges bic 2=0 ∧
    (retained pendant 0).card=4 ∧ twiceEdges pendant 0=8 ∧
    (retained pendant 1).card=3 ∧ twiceEdges pendant 1=6 := by decide
theorem opposing : phi (twiceEdges bic 1) (retained bic 1).card=3/5 ∧
    phi (twiceEdges bic 2) (retained bic 2).card=0 ∧
    phi (twiceEdges pendant 0) (retained pendant 0).card=2/3 ∧
    phi (twiceEdges pendant 1) (retained pendant 1).card=1 := by
  rcases counts with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
  rw [h1,h2,h3,h4,h5,h6,h7,h8]
  norm_num [phi]
#print axioms counts
#print axioms opposing
end LeanMathProofs.Range1901_1950.N1945

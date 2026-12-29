import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Int.Order.Basic
/-! Closeness centrality via the Condorcet principle, Social Networks 74
(2023)13–18, characterization section.
https://www.sciencedirect.com/science/article/pii/S0378873323000059
Distance-based centrality and majority comparison for adjacent vertices,
specialized to paired integral distance profiles (neighbor distances
differ by at most one). This is the local distance-profile formulation;
no global graph-ranking characterization theorem is claimed.
-/
namespace LeanMathProofs.Range0651_0700.N0696
def profileOK (p : List (ℤ × ℤ)) : Prop :=
  ∀ ab ∈ p, 0 ≤ ab.1 ∧ 0 ≤ ab.2 ∧ ab.1 ≤ ab.2+1 ∧ ab.2 ≤ ab.1+1

def votesL (p : List (ℤ × ℤ)) : ℕ := (p.filter fun ab => ab.1 < ab.2).length
def votesR (p : List (ℤ × ℤ)) : ℕ := (p.filter fun ab => ab.2 < ab.1).length

structure Centrality where
  score : List ℤ → ℤ
  anonymous : ∀ u v, u.Perm v → score u = score v
  majority : ∀ p, profileOK p →
    (score (p.map Prod.snd) ≤ score (p.map Prod.fst) ↔ votesR p ≤ votesL p)

theorem distanceDiff (p : List (ℤ × ℤ)) (hp : profileOK p) :
    (p.map Prod.snd).sum - (p.map Prod.fst).sum = (votesL p : ℤ) - (votesR p : ℤ) := by
  induction p with
  | nil => simp [votesL,votesR]
  | cons ab t ih =>
    have hab := hp ab (by simp)
    have hrest : profileOK t := fun x hx => hp x (List.mem_cons_of_mem _ hx)
    have h := ih hrest
    rcases lt_trichotomy ab.1 ab.2 with hlt|heq|hgt
    · have hnot : ¬ ab.2 < ab.1 := by omega
      simp [votesL,votesR,hlt,hnot] at h ⊢
      omega
    · have hnot1 : ¬ ab.1 < ab.2 := by omega
      have hnot2 : ¬ ab.2 < ab.1 := by omega
      simp [votesL,votesR,hnot1,hnot2] at h ⊢
      omega
    · have hnot : ¬ ab.1 < ab.2 := by omega
      simp [votesL,votesR,hgt,hnot] at h ⊢
      omega

theorem localRanking (C : Centrality) (p : List (ℤ × ℤ)) (hp : profileOK p) :
    C.score (p.map Prod.snd) ≤ C.score (p.map Prod.fst) ↔
      (p.map Prod.fst).sum ≤ (p.map Prod.snd).sum := by
  rw [C.majority p hp]
  have h := distanceDiff p hp
  omega

def model : Centrality where
  score u := -u.sum
  anonymous := fun u v h => congrArg Neg.neg h.sum_eq
  majority p hp := by
    have h := distanceDiff p hp
    omega

theorem concrete :
    model.score ([0,1,1,2] : List ℤ) > model.score [1,0,2,3] := by decide
#print axioms distanceDiff
#print axioms localRanking
#print axioms model
#print axioms concrete
end LeanMathProofs.Range0651_0700.N0696

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
/-! Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2020/2020FermatContest.html
Q21. Four diameters through central circle 36. Opposite positive
distinct labels form unordered factor pairs of72 (2592/36), excluding
36 itself. Normalize smaller label first. Distinct normalized allowed
pairs have disjoint labels; choose four of the five such pairs. -/
namespace LeanMathProofs.Range0551_0600.N0592
def allowed : Finset (ℕ×ℕ) := {(1,72),(3,24),(4,18),(6,12),(8,9)}
theorem pair_iff (a b : ℕ) : (a,b)∈allowed ↔
    0<a ∧ a<b ∧ a≠36 ∧ b≠36 ∧ a*b=72 := by
  constructor
  · intro h
    simp [allowed] at h
    rcases h with h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;> decide
  · rintro ⟨ha,hab,ha36,hb36,hm⟩
    have h8 : a≤8 := by
      by_contra H
      have ha9 : 9≤a := by omega
      have hb10 : 10≤b := by omega
      nlinarith [Nat.mul_le_mul ha9 hb10]
    interval_cases a <;> simp [allowed] <;> omega
theorem disjoint_labels (p q : ℕ×ℕ) (hp : p∈allowed) (hq : q∈allowed) (h : p≠q) :
    p.1≠q.1 ∧ p.1≠q.2 ∧ p.2≠q.1 ∧ p.2≠q.2 := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  simp [allowed] at hp hq
  rcases hp with hp|hp|hp|hp|hp <;> obtain ⟨rfl,rfl⟩ := hp <;>
    rcases hq with hq|hq|hq|hq|hq <;> obtain ⟨rfl,rfl⟩ := hq <;> simp_all
open scoped BigOperators
def score (s : Finset (ℕ×ℕ)) : ℕ := 36+(∑ p ∈ s, (p.1+p.2))
def valid (s : Finset (ℕ×ℕ)) : Prop := s⊆allowed ∧ s.card=4
theorem upper (s : Finset (ℕ×ℕ)) (h : valid s) : score s≤176 := by
  obtain ⟨hs,hc⟩:=h
  have ha : allowed.card=5 := by decide
  have hdiff : (allowed\s).card=1 := by rw [Finset.card_sdiff hs,ha,hc]
  obtain ⟨p,hp⟩:=Finset.card_eq_one.mp hdiff
  have hpa : p∈allowed := by
    have hmem : p∈allowed\s := by rw [hp]; simp
    exact (Finset.mem_sdiff.mp hmem).1
  have hlow : 17≤p.1+p.2 := by
    rcases p with ⟨a,b⟩
    simp [allowed] at hpa
    rcases hpa with h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;> decide
  have hsum := Finset.sum_sdiff (f:=fun p : ℕ×ℕ => p.1+p.2) hs
  have htot : (∑ p ∈ allowed, (p.1+p.2))=157 := by decide
  rw [hp,Finset.sum_singleton,htot] at hsum
  change p.1+p.2+(∑ q ∈ s, (q.1+q.2))=157 at hsum
  unfold score
  omega
theorem optimum : (∃ s, valid s ∧ score s=176) ∧
    (∀ s,valid s → score s≤176) := by
  exact ⟨⟨{(1,72),(3,24),(4,18),(6,12)},by unfold valid; decide,by decide⟩,upper⟩
#print axioms pair_iff
#print axioms disjoint_labels
#print axioms upper
#print axioms optimum
end LeanMathProofs.Range0551_0600.N0592

import Mathlib.Data.List.Nodup
import Mathlib.Data.List.ProdSigma
/-! CEMC Galois 2019 Q4(b). Exact ordered nonzero decimal digit tuples.
A tuple is bad iff its count of some digit d exceeds d. For 4 digits,
only digits 1,2,3 can violate that requirement. -/
namespace LeanMathProofs.Range0801_0850.N0842
def digits : List ℕ := (List.range 9).map (·+1)
def outcomes : List (ℕ × ℕ × ℕ × ℕ) := digits.product (digits.product (digits.product digits))
abbrev bad (a b c d : ℕ) : Prop :=
  [a,b,c,d].count 1 > 1 ∨ [a,b,c,d].count 2 > 2 ∨ [a,b,c,d].count 3 > 3

theorem digits_exact (d : ℕ) : d∈digits ↔ 1≤d ∧ d≤9 := by
  simp [digits]
  constructor
  · rintro ⟨x,hx,rfl⟩
    omega
  · intro h
    exact ⟨d-1,by omega,by omega⟩

theorem outcomes_exact (a b c d : ℕ) : (a,b,c,d)∈outcomes ↔
    (1≤a ∧ a≤9) ∧ (1≤b ∧ b≤9) ∧ (1≤c ∧ c≤9) ∧ (1≤d ∧ d≤9) := by
  simp [outcomes,digits_exact]

theorem outcomes_nodup : outcomes.Nodup := by
  unfold outcomes
  have hd : digits.Nodup := by decide
  exact hd.product (hd.product (hd.product hd))

theorem bad_exact (a b c d : ℕ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) :
    bad a b c d ↔ ∃ k : ℕ, [a,b,c,d].count k > k := by
  unfold bad
  constructor
  · rintro (h|h|h)
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
  · rintro ⟨k,h⟩
    have hbnd : [a,b,c,d].count k ≤ [a,b,c,d].length := List.count_le_length
    simp at hbnd
    have hn : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
    rcases hn with rfl|rfl|rfl|rfl
    · simp [show a≠0 by omega,show b≠0 by omega,show c≠0 by omega,show d≠0 by omega] at h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

def picked := outcomes.filter fun t => decide (bad t.1 t.2.1 t.2.2.1 t.2.2.2)
def countFirst (a : ℕ) : ℕ :=
  ((digits.product (digits.product digits)).filter fun t =>
    decide (bad a t.1 t.2.1 t.2.2)).length

theorem partition : picked.length = (digits.map countFirst).sum := by
  unfold picked outcomes countFirst
  change ((digits.flatMap (fun a => (digits.product (digits.product digits)).map
    (fun t => (a,t)))).filter _).length = _
  rw [List.filter_flatMap,List.length_flatMap]
  simp only [List.filter_map,List.length_map,Function.comp_def]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem answer : picked.length=451 := by
  rw [partition]
  decide
#print axioms outcomes_exact
#print axioms outcomes_nodup
#print axioms bad_exact
#print axioms answer
end LeanMathProofs.Range0801_0850.N0842

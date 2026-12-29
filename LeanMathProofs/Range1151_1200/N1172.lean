import Mathlib.Tactic
/-! CMS COMC 2005 A8, exam p.3. Exact finite-sum witness and no 11-term representation.
https://cms.math.ca/wp-content/uploads/2024/06/comc2005-exam-en.pdf#page=3 -/
namespace LeanMathProofs.Range1151_1200.N1172
def sumConsecutive (a k:ℕ):ℕ := ∑ i ∈ Finset.range k, (a+i)
theorem twiceSum (a k:ℕ) :
    2*sumConsecutive a k+k=k*(2*a+k) := by
  induction k with
  | zero => simp [sumConsecutive]
  | succ k ih =>
    simp only [sumConsecutive,Finset.sum_range_succ] at ih ⊢
    nlinarith [ih]
def representable (n k:ℕ):Prop := ∃ a:ℕ,0<a ∧ sumConsecutive a k=n
theorem noEleven : ¬representable 315 11 := by
  rintro ⟨a,ha,he⟩
  have h:=twiceSum a 11
  rw [he] at h
  omega
def lengths : Finset ℕ := {2,3,5,6,7,9,10,14,15,18,21}
theorem many : lengths.card=11 ∧ ∀ k∈lengths, 1<k ∧ representable 315 k := by
  constructor
  · decide
  · intro k hk
    simp [lengths] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨by decide,157,by decide,by decide⟩
    · exact ⟨by decide,104,by decide,by decide⟩
    · exact ⟨by decide,61,by decide,by decide⟩
    · exact ⟨by decide,50,by decide,by decide⟩
    · exact ⟨by decide,42,by decide,by decide⟩
    · exact ⟨by decide,31,by decide,by decide⟩
    · exact ⟨by decide,27,by decide,by decide⟩
    · exact ⟨by decide,16,by decide,by decide⟩
    · exact ⟨by decide,14,by decide,by decide⟩
    · exact ⟨by decide,9,by decide,by decide⟩
    · exact ⟨by decide,5,by decide,by decide⟩
theorem answer : ∃ n:ℕ, 0<n ∧ n<400 ∧ ¬representable n 11 ∧
    ∃ S:Finset ℕ, 11≤S.card ∧ ∀ k∈S, 1<k ∧ representable n k :=
    ⟨315,by decide,by decide,noEleven,lengths,by rw [many.1],many.2⟩
#print axioms twiceSum
#print axioms noEleven
#print axioms many
#print axioms answer
end LeanMathProofs.Range1151_1200.N1172

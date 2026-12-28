import Mathlib
namespace Batch26.BickleZagrebEdgeIntersection
open scoped BigOperators
variable {V E : Type*} [DecidableEq V] [DecidableEq E]
variable (s : Finset E) (a b : E → V)
def incident (v : V) : Finset E := s.filter fun e=>a e=v ∨ b e=v
def deg (v : V) : ℕ := (incident s a b v).card
def M1 : ℕ := ∑ e ∈ s, (deg s a b (a e)+deg s a b (b e))
theorem endpoint_intersection (hloop : ∀ e∈s,a e≠b e)
    (hsimple : ∀ e∈s,∀ f∈s,
      ((a e=a f ∧ b e=b f) ∨ (a e=b f ∧ b e=a f)) → e=f)
    (e : E) (he : e∈s) :
    incident s a b (a e) ∩ incident s a b (b e) = {e} := by
  ext f
  simp [incident]
  constructor
  · rintro ⟨⟨hf,hfa⟩,_,hfb⟩
    rcases hfa with hfa|hfa <;> rcases hfb with hfb|hfb
    · exact (hloop e he (hfa.symm.trans hfb)).elim
    · exact hsimple f hf e he (Or.inl ⟨hfa,hfb⟩)
    · exact hsimple f hf e he (Or.inr ⟨hfb,hfa⟩)
    · exact (hloop e he (hfa.symm.trans hfb)).elim
  · intro h;subst f; simp [he]
theorem degree_sum (hloop : ∀ e∈s,a e≠b e)
    (hsimple : ∀ e∈s,∀ f∈s,
      ((a e=a f ∧ b e=b f) ∨ (a e=b f ∧ b e=a f)) → e=f)
    (e : E) (he : e∈s) :
    deg s a b (a e)+deg s a b (b e) ≤ s.card+1 := by
  have hh := Finset.card_union_add_card_inter (incident s a b (a e)) (incident s a b (b e))
  rw [endpoint_intersection s a b hloop hsimple e he,Finset.card_singleton] at hh
  have hsub : incident s a b (a e)∪incident s a b (b e) ⊆ s := by
    intro x hx
    rcases Finset.mem_union.mp hx with h|h <;> exact (Finset.mem_filter.mp h).1
  have hcard := Finset.card_le_card hsub
  unfold deg
  omega
theorem zagreb_upper (hloop : ∀ e∈s,a e≠b e)
    (hsimple : ∀ e∈s,∀ f∈s,
      ((a e=a f ∧ b e=b f) ∨ (a e=b f ∧ b e=a f)) → e=f) :
    M1 s a b ≤ s.card*(s.card+1) := by
  unfold M1
  calc
    _ ≤ ∑ _e ∈ s, (s.card+1) := Finset.sum_le_sum fun e he=>degree_sum s a b hloop hsimple e he
    _ = _ := by simp [mul_comm]
#print axioms endpoint_intersection
#print axioms zagreb_upper
#print axioms degree_sum
end Batch26.BickleZagrebEdgeIntersection

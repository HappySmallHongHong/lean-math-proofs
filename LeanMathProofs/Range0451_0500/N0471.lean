import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.IntervalCases
/-! Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2023/2023FermatContest.html
Q21. Five squares in a row separated by four circles; circles equal
the sums of neighbouring squares. A permutation of the nine given numbers
is exactly a valid filling. Maximize the sum of the left/right squares. -/
namespace LeanMathProofs.Range0451_0500.N0471
def valid (a b c d e : ℕ) : Prop :=
  [a,a+b,b,b+c,c,c+d,d,d+e,e].Perm [1,2,4,5,6,9,10,11,13]
theorem sum_perm {l r : List ℕ} (h : l.Perm r) : l.sum=r.sum := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [ih]
  | swap a b l => simp [Nat.add_comm,Nat.add_left_comm]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
theorem upper (a b c d e : ℕ) (h : valid a b c d e) : a+e≤20 := by
  unfold valid at h
  have hs := sum_perm h
  simp at hs
  have hb := h.mem_iff.mp (show b ∈ [a,a+b,b,b+c,c,c+d,d,d+e,e] by simp)
  have hc := h.mem_iff.mp (show c ∈ [a,a+b,b,b+c,c,c+d,d,d+e,e] by simp)
  have hd := h.mem_iff.mp (show d ∈ [a,a+b,b,b+c,c,c+d,d,d+e,e] by simp)
  have hn : [a,a+b,b,b+c,c,c+d,d,d+e,e].Nodup := h.nodup_iff.mpr (by decide)
  simp at hb hc hd hn
  omega
theorem optimum : (∃ a b c d e, valid a b c d e ∧ a+e=20) ∧
    (∀ a b c d e,valid a b c d e → a+e≤20) := by
  exact ⟨⟨9,1,4,2,11,by unfold valid; decide,by decide⟩,upper⟩
#print axioms upper
#print axioms optimum
end LeanMathProofs.Range0451_0500.N0471

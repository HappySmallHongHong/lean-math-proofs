import Mathlib.Data.List.Sort
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
namespace LeanMathProofs.Range0351_0400.N0353
-- Face labels down, up, front, back, left, right.
def Valid (d u f b l r : ℕ) : Prop :=
  (∀ x∈[d,u,f,b,l,r],1≤x ∧ x≤10) ∧ [d,u,f,b,l,r].Nodup ∧
  d+f+l=19 ∧ d+f+r=14 ∧ d+b+r=21 ∧ d+b+l=26 ∧
  u+f+l=14 ∧ u+f+r=9 ∧ u+b+r=16 ∧ u+b+l=21
set_option maxHeartbeats 4000000 in
theorem classification (d u f b l r : ℕ) (h : Valid d u f b l r) :
    (d=7∧u=2∧f=3∧b=10∧l=9∧r=4) ∨
    (d=9∧u=4∧f=3∧b=10∧l=7∧r=2) := by
  obtain ⟨hbound,hnodup,h1,h2,h3,h4,h5,h6,h7,h8⟩ := h
  have hf : f≤3 := by have hb := (hbound b (by simp)).2; omega
  have hu : u≤5 := by have hd := (hbound d (by simp)).2; omega
  have hr : r≤5 := by have hl := (hbound l (by simp)).2; omega
  have hf0 := (hbound f (by simp)).1
  have hu0 := (hbound u (by simp)).1
  have hr0 := (hbound r (by simp)).1
  simp [List.nodup_cons] at hnodup
  interval_cases f <;> interval_cases u <;> interval_cases r <;> omega
def smallestProduct (d u f b l r : ℕ) :=
  (([d,u,f,b,l,r].insertionSort (·≤·)).take 4).prod
theorem answer (d u f b l r : ℕ) (h : Valid d u f b l r) :
    smallestProduct d u f b l r = 168 := by
  rcases classification d u f b l r h with h|h <;>
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := h <;> decide
theorem attained : Valid 7 2 3 10 9 4 := by norm_num [Valid,List.nodup_cons]
end LeanMathProofs.Range0351_0400.N0353
#print axioms LeanMathProofs.Range0351_0400.N0353.classification
#print axioms LeanMathProofs.Range0351_0400.N0353.answer
#print axioms LeanMathProofs.Range0351_0400.N0353.attained

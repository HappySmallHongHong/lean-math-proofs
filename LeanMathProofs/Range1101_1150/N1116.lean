import Mathlib.Tactic
/-! CMS COMC 2009 A5, exam p.2.
https://cms.math.ca/wp-content/uploads/2024/06/comc2009-exam-en.pdf#page=2
Actual finite paths on the graph A--B--C, initial island A, twenty bridge crossings. -/
namespace LeanMathProofs.Range1101_1150.N1116
open Finset
inductive Island | A | B | C deriving DecidableEq, Repr
open Island
def paths : ℕ→Island→Finset (List Island)
  | 0,_ => {[]}
  | n+1,A => (paths n B).image (List.cons B)
  | n+1,C => (paths n B).image (List.cons B)
  | n+1,B => (paths n A).image (List.cons A) ∪ (paths n C).image (List.cons C)
def valid : Island→List Island→Prop
  | _,[] => True
  | A,i::xs => i=B ∧ valid i xs
  | C,i::xs => i=B ∧ valid i xs
  | B,i::xs => (i=A ∨ i=C) ∧ valid i xs
theorem membership (n:ℕ) (i:Island) (xs:List Island) :
    xs∈paths n i ↔ xs.length=n ∧ valid i xs := by
  induction n generalizing i xs with
  | zero => cases xs <;> cases i <;> simp [paths,valid]
  | succ n ih =>
    cases xs with
    | nil => cases i <;> simp [paths]
    | cons j xs =>
      cases i <;> cases j <;> simp [paths,valid,ih]
theorem count_A (n:ℕ) : (paths (n+1) A).card=(paths n B).card := by
  simp [paths,card_image_of_injective _ (List.cons_injective)]
theorem count_C (n:ℕ) : (paths (n+1) C).card=(paths n B).card := by
  simp [paths,card_image_of_injective _ (List.cons_injective)]
theorem count_B (n:ℕ) : (paths (n+1) B).card=(paths n A).card+(paths n C).card := by
  have hd : Disjoint ((paths n A).image (List.cons A)) ((paths n C).image (List.cons C)) := by
    rw [disjoint_left]
    intro l hl1 hl2
    rcases mem_image.mp hl1 with ⟨x,_,rfl⟩
    rcases mem_image.mp hl2 with ⟨y,_,hy⟩
    cases hy
  simp only [paths,card_union_of_disjoint hd,
      card_image_of_injective _ (List.cons_injective),card_image_of_injective _ (List.cons_injective)]
theorem equal_ends (n:ℕ) : (paths n A).card=(paths n C).card := by cases n <;> simp [paths]
theorem even_count (n:ℕ) : (paths (2*n) A).card=2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,count_A,count_B,←equal_ends,ih,pow_succ]
    omega
theorem answer : (paths 20 A).card=1024 := by rw [show 20=2*10 by decide,even_count]; decide
#print axioms membership
#print axioms even_count
#print axioms answer
end LeanMathProofs.Range1101_1150.N1116

import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace LeanMathProofs.Range0601_0650.N0639
open scoped BigOperators

abbrev Cell := Fin 3 × Fin 3 × Fin 3
abbrev Labels := ℕ × ℕ × ℕ

def validLabels (l : Labels) : Prop :=
  1≤l.1 ∧ l.1≤6 ∧ 1≤l.2.1 ∧ l.2.1≤6 ∧ 1≤l.2.2 ∧ l.2.2≤6 ∧
  l.1≠l.2.1 ∧ l.1≠l.2.2 ∧ l.2.1≠l.2.2 ∧
  l.1+l.2.1≠7 ∧ l.1+l.2.2≠7 ∧ l.2.1+l.2.2≠7

def score (p : Cell) (l : Labels) : ℕ :=
  (if p.1=0 then l.1 else 0)+(if p.2.1=0 then l.2.1 else 0)+(if p.2.2=0 then l.2.2 else 0)

def visible (p : Cell) : ℕ :=
  (if p.1=0 then 1 else 0)+(if p.2.1=0 then 1 else 0)+(if p.2.2=0 then 1 else 0)

def bound (p : Cell) : ℕ :=
  match visible p with
  | 0 => 0
  | 1 => 6
  | 2 => 11
  | _ => 15

private theorem local_bound (p : Cell) (l : Labels) (h : validLabels l) :
    score p l≤bound p := by
  rcases l with ⟨a,b,c⟩
  unfold validLabels at h
  dsimp at h
  unfold score bound visible
  split_ifs <;> simp <;> omega

theorem upper (f : Cell → Labels) (h : ∀ p, validLabels (f p)) :
    (∑ p, score p (f p))≤153 := by
  calc
    (∑ p, score p (f p))≤∑ p, bound p :=
      Finset.sum_le_sum (fun p _ => local_bound p (f p) (h p))
    _=153 := by decide +kernel

def orient (p : Cell) : Labels :=
  if p.1=0 then
    if p.2.1=0 then (6,5,4) else if p.2.2=0 then (6,4,5) else (6,5,4)
  else if p.2.1=0 then
    if p.2.2=0 then (4,6,5) else (5,6,4)
  else if p.2.2=0 then (5,4,6) else (6,5,4)

theorem attained : (∀ p, validLabels (orient p)) ∧ (∑ p, score p (orient p))=153 := by
  constructor
  · intro p; unfold validLabels orient
    split_ifs <;> decide
  · decide +kernel

#print axioms upper
#print axioms attained
end LeanMathProofs.Range0601_0650.N0639

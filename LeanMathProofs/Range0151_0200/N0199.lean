import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
/- Source: https://bellman.ciencias.uniovi.es/~emiranda/2monot-journal-final.pdf#page=4
Normalized 2-monotone capacity; prove conjugate 2-alternating capacity
and its monotonicity via event complementation.
-/
namespace LeanMathProofs.Range0151_0200.N0199
def un {α} (A B : α → Prop) := fun x => A x ∨ B x
def inter {α} (A B : α → Prop) := fun x => A x ∧ B x
def co {α} (A : α → Prop) := fun x => ¬ A x
structure LowerCap (α : Type) where
  μ : (α → Prop) → ℝ
  empty : μ (fun _ => False) = 0
  full : μ (fun _ => True) = 1
  mono : ∀ A B, (∀ x, A x → B x) → μ A ≤ μ B
  superMod : ∀ A B, μ A+μ B ≤ μ (un A B)+μ (inter A B)
def dual {α} (C : LowerCap α) (A : α → Prop) := 1-C.μ (co A)
theorem dualMono {α} (C : LowerCap α) (A B : α → Prop)
    (h : ∀ x, A x → B x) : dual C A ≤ dual C B := by
  have hh := C.mono (co B) (co A) (fun x hn hx => hn (h x hx))
  unfold dual; linarith
theorem dualAlternating {α} (C : LowerCap α) (A B : α → Prop) :
    dual C (un A B)+dual C (inter A B) ≤ dual C A+dual C B := by
  have e1 : co (un A B) = inter (co A) (co B) := by
    funext x; apply propext; simp [co,un,inter]
  have e2 : co (inter A B) = un (co A) (co B) := by
    classical
    funext x; apply propext; by_cases ha : A x <;> simp [co,un,inter,ha]
  have h := C.superMod (co A) (co B)
  unfold dual; rw [e1,e2]; linarith
noncomputable def witness : LowerCap Bool := by
  classical
  exact {
  μ A := if A true then 1 else 0
  empty := by simp
  full := by simp
  mono := by
    intro A B h
    by_cases ha : A true
    · simp [ha,h true ha]
    · by_cases hb : B true <;> simp [ha,hb]
  superMod := by
    intro A B
    by_cases ha : A true <;> by_cases hb : B true <;> norm_num [un,inter,ha,hb]
  }
#print axioms dualMono
#print axioms dualAlternating
#print axioms witness
end LeanMathProofs.Range0151_0200.N0199

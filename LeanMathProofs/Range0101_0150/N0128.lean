import Lean
/- Source: https://d-nb.info/105413524X/34#page=80
Finite maxitive possibility measures (two-valued scale). Derive monotonicity
and dual minitivity of necessity. -/
namespace LeanMathProofs.Range0101_0150.N0128
def union {α} (A B : α → Prop) := fun x => A x ∨ B x
def inter {α} (A B : α → Prop) := fun x => A x ∧ B x
def compl {α} (A : α → Prop) := fun x => ¬ A x
structure PM (α : Type) where
  pi : (α → Prop) → Bool
  empty : pi (fun _ => False) = false
  full : pi (fun _ => True) = true
  maxitive : ∀ A B, pi (union A B) = (pi A || pi B)
def necessity {α} (P : PM α) (A : α → Prop) := !(P.pi (compl A))
theorem minitive {α} (P : PM α) (A B : α → Prop) :
    necessity P (inter A B) = (necessity P A && necessity P B) := by
  have eq : compl (inter A B) = union (compl A) (compl B) := by
    funext x; apply propext
    constructor
    · intro h
      by_cases ha : A x
      · exact Or.inr (fun hb => h ⟨ha,hb⟩)
      · exact Or.inl ha
    · intro h hx; exact h.elim (fun hn => hn hx.1) (fun hn => hn hx.2)
  unfold necessity
  rw [eq,P.maxitive]
  cases P.pi (compl A) <;> cases P.pi (compl B) <;> rfl
theorem monotone {α} (P : PM α) (A B : α → Prop)
    (h : ∀ x, A x → B x) (hA : P.pi A = true) : P.pi B = true := by
  have e : union A B = B := by
    funext x; apply propext; exact ⟨fun hx => hx.elim (h x) id,Or.inr⟩
  have he := P.maxitive A B
  rw [e,hA] at he
  exact he
noncomputable def pointModel : PM Bool where
  pi A := @decide (A true) (Classical.propDecidable _)
  empty := by simp
  full := by simp
  maxitive := by
    intro A B
    classical
    by_cases ha : A true <;> by_cases hb : B true <;> simp [union,ha,hb]
#print axioms minitive
#print axioms monotone
#print axioms pointModel
end LeanMathProofs.Range0101_0150.N0128

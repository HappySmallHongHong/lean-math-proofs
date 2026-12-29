import Mathlib.Tactic
namespace LeanMathProofs.Range0601_0650.N0630
def EP (a : ℕ) : Prop := 0<a ∧ a%2=0
instance (a : ℕ) : Decidable (EP a) := by unfold EP; infer_instance
def Step (a b : ℕ) : Prop := ∃ m : ℕ, 10≤m ∧ m≤50 ∧ a=b*m
def Terminal (a : ℕ) : Prop := ∀ b, EP b → ¬ Step a b
inductive Leistra : List ℕ → Prop
| last (a : ℕ) : EP a → Terminal a → Leistra [a]
| cons (a b : ℕ) (bs : List ℕ) : EP a → Step a b → Leistra (b::bs) → Leistra (a::b::bs)
lemma first_EP {a : ℕ} {as : List ℕ} (h : Leistra (a::as)) : EP a := by
  cases h <;> assumption
lemma small_terminal (a : ℕ) (ha : a<20) : Terminal a := by
  rintro b ⟨hb,hb2⟩ ⟨m,hm,hm',he⟩
  have hb' : 2≤b := by omega
  have h : 20≤b*m := by
    exact Nat.mul_le_mul hb' hm
  omega
lemma small_sequence {a : ℕ} {as : List ℕ} (ha : a<20) (h : Leistra (a::as)) : as=[] := by
  cases h with
  | last => rfl
  | cons a b bs hA hstep hrest =>
    exact False.elim (small_terminal a ha b (first_EP hrest) hstep)
lemma next216 (b : ℕ) (hb : EP b) (h : Step 216 b) :
    b=18 ∨ b=12 ∨ b=8 ∨ b=6 := by
  obtain ⟨hb0,hb2⟩ := hb
  obtain ⟨m,hm,hm',he⟩ := h
  interval_cases m <;> omega
lemma ex18 : Leistra [216,18] := by
  exact Leistra.cons 216 18 [] (by decide) ⟨12,by decide,by decide,by decide⟩
    (Leistra.last 18 (by decide) (small_terminal 18 (by decide)))
lemma ex12 : Leistra [216,12] := by
  exact Leistra.cons 216 12 [] (by decide) ⟨18,by decide,by decide,by decide⟩
    (Leistra.last 12 (by decide) (small_terminal 12 (by decide)))
lemma ex8 : Leistra [216,8] := by
  exact Leistra.cons 216 8 [] (by decide) ⟨27,by decide,by decide,by decide⟩
    (Leistra.last 8 (by decide) (small_terminal 8 (by decide)))
lemma ex6 : Leistra [216,6] := by
  exact Leistra.cons 216 6 [] (by decide) ⟨36,by decide,by decide,by decide⟩
    (Leistra.last 6 (by decide) (small_terminal 6 (by decide)))
theorem solution (as : List ℕ) :
    Leistra (216::as) ↔ as=[18] ∨ as=[12] ∨ as=[8] ∨ as=[6] := by
  constructor
  · intro h
    cases h with
    | last a ha ht =>
      exact False.elim (ht 18 (by decide) ⟨12,by decide,by decide,by decide⟩)
    | cons a b bs ha hs hr =>
      have hb := next216 b (first_EP hr) hs
      have hsmall : b<20 := by omega
      have hbs := small_sequence hsmall hr
      subst bs
      rcases hb with rfl|rfl|rfl|rfl <;> simp
  · rintro (rfl|rfl|rfl|rfl)
    · exact ex18
    · exact ex12
    · exact ex8
    · exact ex6
#print axioms solution
end LeanMathProofs.Range0601_0650.N0630

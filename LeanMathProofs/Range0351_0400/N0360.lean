import Mathlib.Logic.Relation
import Mathlib.Tactic.NormNum
namespace LeanMathProofs.Range0351_0400.N0360
def Step (a b : ℕ) : Prop :=
  1≤a ∧ a≤10 ∧ 1≤b ∧ b≤10 ∧ (b+2=a ∨ b=2*a)
abbrev Reach := Relation.ReflTransGen Step
inductive Walk : List ℕ → Prop
| nil : Walk []
| one (x) : Walk [x]
| cons (x y : ℕ) (l : List ℕ) : Step x y → Walk (y::l) → Walk (x::y::l)
private theorem even_step {a b} (h : Step a b) (he : a%2=0) : b%2=0 := by
  unfold Step at h
  omega
private theorem even_reach {a b} (h : Reach a b) (he : a%2=0) : b%2=0 := by
  induction h with
  | refl => exact he
  | tail _ hs ih => exact even_step hs ih
private theorem small_even_step {a b} (h : Step a b)
    (ha : a=1∨(a≤8∧a%2=0)) : b=1∨(b≤8∧b%2=0) := by
  unfold Step at h
  omega
private theorem from_one {b : ℕ} (h : Reach 1 b) : b=1∨(b≤8∧b%2=0) := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ hs ih => exact small_even_step hs ih
private theorem from_head {a : ℕ} {l : List ℕ} (hw : Walk (a::l))
    (b : ℕ) (hb : b∈a::l) : Reach a b := by
  cases hw with
  | one x =>
    simp at hb
    subst b
    exact Relation.ReflTransGen.refl
  | cons x y l hs ht =>
    rcases List.mem_cons.mp hb with rfl|hb
    · exact Relation.ReflTransGen.refl
    · exact (Relation.ReflTransGen.single hs).trans (from_head ht b hb)
termination_by l.length
private theorem comparable (l : List ℕ) (hw : Walk l) (a b : ℕ)
    (ha : a∈l) (hb : b∈l) : Reach a b ∨ Reach b a := by
  induction hw with
  | nil => simp at ha
  | one x =>
    simp at ha hb
    subst a; subst b
    exact Or.inl Relation.ReflTransGen.refl
  | cons x y l hs ht ih =>
    have hwalk := Walk.cons x y l hs ht
    rcases List.mem_cons.mp ha with rfl|ha
    · exact Or.inl (from_head hwalk b hb)
    rcases List.mem_cons.mp hb with rfl|hb
    · exact Or.inr (from_head hwalk a ha)
    exact ih ha hb
theorem no_tour (l : List ℕ) (hw : Walk l) :
    ¬(∀ x,1≤x → x≤10 → x∈l) := by
  intro h
  rcases comparable l hw 1 10 (h 1 (by decide) (by decide)) (h 10 (by decide) (by decide)) with hr|hr
  · have hh := from_one hr
    omega
  · have hh := even_reach hr (by decide)
    omega
end LeanMathProofs.Range0351_0400.N0360
#print axioms LeanMathProofs.Range0351_0400.N0360.no_tour

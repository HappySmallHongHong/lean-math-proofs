import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Option
/-! Masatlioglu–Ok, Rational choice with status quo bias, JET 121 (2005)
1–29, §§2.1–2.2, basic choice correspondence: alpha, beta, D, SQI, SQB.
https://www.econweb.umd.edu/~masatlioglu/SQB.pdf#page=6
Finite alternatives, option-valued status quo; valid menus nonempty
and contain the designated status quo if there is one.
-/
namespace LeanMathProofs.Range0751_0800.N0796

def valid {X : Type*} (s : Finset X) (x : Option X) : Prop :=
  s.Nonempty ∧ ∀ a, x = some a → a ∈ s

structure BasicChoice (X : Type*) [DecidableEq X] where
  c : Finset X → Option X → Finset X
  subset : ∀ s x, valid s x → c s x ⊆ s
  nonempty : ∀ s x, valid s x → (c s x).Nonempty
  alpha : ∀ s t x, valid s x → valid t x → t ⊆ s → ∀ y ∈ t, y ∈ c s x → y ∈ c t x
  beta : ∀ s t x, valid s x → valid t x → s ⊆ t → ∀ y z, y ∈ c s x → z ∈ c s x →
    z ∈ c t x → y ∈ c t x
  dominance : ∀ s t x y, valid s x → valid t x → s ⊆ t → c s x = {y} →
    y ∈ c t none → y ∈ c t x
  irrelevant : ∀ s x y, valid s (some x) → y ∈ c s (some x) →
    (¬ ∃ t : Finset X, valid t (some x) ∧ t ⊆ s ∧ t ≠ {x} ∧ x ∈ c t (some x)) →
    y ∈ c s none
  bias : ∀ s x, valid s x → ∀ y ∈ c s x, c s (some y) = {y}

variable {X : Type*} [DecidableEq X]
def reveals (C : BasicChoice X) (y x : X) : Prop := y ∈ C.c {x,y} (some x)

theorem pairValid (a b : X) : valid ({a,b} : Finset X) (some a) :=
  ⟨⟨a,by simp⟩,by intro z h; simpa using Or.inl (Option.some.inj h).symm⟩

theorem antisymmetry (C : BasicChoice X) (a b : X) (h1 : reveals C a b) (h2 : reveals C b a) : a = b := by
  have h := C.bias {a,b} (some a) (pairValid a b) b h2
  unfold reveals at h1
  rw [Finset.pair_comm b a,h] at h1
  simpa using h1

theorem transitive (C : BasicChoice X) (a b c : X) (hab : reveals C a b) (hbc : reveals C b c) :
    reveals C a c := by
  by_cases hab' : a = b
  · simpa [hab'] using hbc
  by_cases hbc' : b = c
  · simpa [← hbc'] using hab
  by_cases hac' : a = c
  · subst c
    have h := C.nonempty {a,a} (some a) (pairValid a a)
    obtain ⟨z,hz⟩ := h
    have hz' := C.subset _ _ (pairValid a a) hz
    simp at hz'
    simpa [reveals,hz'] using hz
  let S : Finset X := {a,b,c}
  have hSa : a ∈ S := by simp [S]
  have hSb : b ∈ S := by simp [S]
  have hSc : c ∈ S := by simp [S]
  have vS (x : X) (hx : x ∈ S) : valid S (some x) :=
    ⟨⟨x,hx⟩,by intro z h; rw [← Option.some.inj h]; exact hx⟩
  have subBA : ({b,a} : Finset X) ⊆ S := by intro x hx; simp [S] at hx ⊢; aesop
  have subCB : ({c,b} : Finset X) ⊆ S := by intro x hx; simp [S] at hx ⊢; aesop
  have subCA : ({c,a} : Finset X) ⊆ S := by intro x hx; simp [S] at hx ⊢; aesop
  have nb : b ∉ C.c S (some c) := by
    intro hb
    have hbb := C.bias S (some c) (vS c hSc) b hb
    have hbm : b ∈ C.c S (some b) := by rw [hbb]; simp
    have hpair := C.alpha S {b,a} (some b) (vS b hSb) (pairValid b a) subBA b (by simp) hbm
    have hsing := C.bias {b,a} (some b) (pairValid b a) b hpair
    unfold reveals at hab
    rw [hsing] at hab
    exact hab' (by simpa using hab)
  have nc : c ∉ C.c S (some c) := by
    intro hc
    have hpair := C.alpha S {c,b} (some c) (vS c hSc) (pairValid c b) subCB c (by simp) hc
    have hs := C.bias {c,b} (some c) (pairValid c b) c hpair
    unfold reveals at hbc
    rw [hs] at hbc
    exact hbc' (by simpa using hbc)
  obtain ⟨z,hz⟩ := C.nonempty S (some c) (vS c hSc)
  have hz' := C.subset S (some c) (vS c hSc) hz
  simp [S] at hz'
  rcases hz' with rfl|rfl|rfl
  · exact C.alpha S {c,z} (some c) (vS c hSc) (pairValid c z) subCA z (by simp) hz
  · exact False.elim (nb hz)
  · exact False.elim (nc hz)

abbrev A := Fin 2
def choice (s : Finset A) (x : Option A) : Finset A :=
  match x with
  | some a => {a}
  | none => s.filter fun a => ∀ b ∈ s, b ≤ a

instance (s : Finset A) (x : Option A) : Decidable (valid s x) := by unfold valid; infer_instance

def model : BasicChoice A where
  c := choice
  subset := by decide
  nonempty := by decide
  alpha := by decide
  beta := by decide
  dominance := by decide
  irrelevant := by decide
  bias := by decide

theorem concrete : model.c {0,1} none = {1} ∧ model.c {0,1} (some 0) = {0} := by decide
#print axioms antisymmetry
#print axioms transitive
#print axioms model
#print axioms concrete
end LeanMathProofs.Range0751_0800.N0796

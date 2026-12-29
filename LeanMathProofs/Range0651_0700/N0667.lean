import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Basic
/-! Masatlioglu, Nakajima, Ozbay, Revealed Attention, AER 102(5),
Definitions 1–2 and Table 1.
https://www.econ.umd.edu/sites/www.econ.umd.edu/files/pubs/Revealed_Attention.pdf#page=5
Finite menus, a strict total preference, and its attention-filter representation.
The empty menu is admitted only with empty attention; choice on it is irrelevant.
-/
namespace LeanMathProofs.Range0651_0700.N0667
structure CLA (X : Type*) [DecidableEq X] where
  prefers : X → X → Prop
  irr : ∀ x, ¬ prefers x x
  trans : ∀ x y z, prefers x y → prefers y z → prefers x z
  total : ∀ x y, x ≠ y → prefers x y ∨ prefers y x
  attention : Finset X → Finset X
  sub : ∀ s, attention s ⊆ s
  inhabited : ∀ s, s.Nonempty → (attention s).Nonempty
  filter : ∀ s x, x ∉ attention s → attention (s.erase x) = attention s
  choose : Finset X → X
  chosen : ∀ s, s.Nonempty → choose s ∈ attention s
  optimal : ∀ s, s.Nonempty → ∀ x ∈ attention s, x ≠ choose s → prefers (choose s) x

variable {X : Type*} [DecidableEq X]
theorem revealsAttention (C : CLA X) (s : Finset X) (x : X)
    (hs : (s.erase x).Nonempty) (h : C.choose (s.erase x) ≠ C.choose s) :
    x ∈ C.attention s := by
  by_contra hn
  have eq := C.filter s x hn
  have hs' : s.Nonempty := by
    obtain ⟨z,hz⟩ := hs
    exact ⟨z,(Finset.mem_erase.mp hz).2⟩
  have hc := C.chosen s hs'
  have hd := C.chosen (s.erase x) hs
  rw [eq] at hd
  have h1 := C.optimal s hs' _ hd h
  have h2 := C.optimal (s.erase x) hs _ (eq.symm ▸ hc) (Ne.symm h)
  exact C.irr _ (C.trans _ _ _ h1 h2)

abbrev A := Fin 3
def attention (s : Finset A) : Finset A :=
  if 0 ∉ s ∧ 1 ∈ s then {1} else s
def prefer (x y : A) : Prop := x = 2 ∧ y ≠ 2 ∨ x = 0 ∧ y = 1
instance (x y : A) : Decidable (prefer x y) := by unfold prefer; infer_instance
def choice (s : Finset A) : A :=
  if 2 ∈ s ∧ (0 ∈ s ∨ 1 ∉ s) then 2 else if 0 ∈ s then 0 else 1

def model : CLA A where
  prefers := prefer
  irr := by decide
  trans := by decide
  total := by decide
  attention := attention
  sub := by decide
  inhabited := by decide
  filter := by decide
  choose := choice
  chosen := by decide
  optimal := by decide

theorem cyclical : model.choose {0,1} = 0 ∧ model.choose {1,2} = 1 ∧
    model.choose {0,2} = 2 := by decide
#print axioms revealsAttention
#print axioms model
#print axioms cyclical
end LeanMathProofs.Range0651_0700.N0667

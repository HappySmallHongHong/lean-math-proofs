import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Tactic
namespace LeanMathProofs.Range0701_0750.N0704
abbrev Vertices := Fin 8 → Bool
def next (i : Fin 8) : Fin 8 := i+1
def legal (v : Vertices) : Prop := ∀ i, ¬(v i = true ∧ v (next i) = true)
def mids (v : Vertices) : Vertices := fun i => !(v i || v (next i))
def exactlyOne (v m : Vertices) : Prop := ∀ i,
    (if v i then 1 else 0)+(if m i then 1 else 0)+(if v (next i) then 1 else 0)= (1:ℕ)
theorem bridge (v m : Vertices) : exactlyOne v m ↔ legal v ∧ m=mids v := by
  constructor
  · intro h
    constructor
    · intro i hi
      have e := h i
      simp [hi.1,hi.2] at e
    · funext i
      have e := h i
      unfold mids
      cases hv : v i <;> cases hn : v (next i) <;> cases hm : m i <;> simp_all
  · rintro ⟨h,rfl⟩ i
    specialize h i
    unfold mids
    cases hv : v i <;> cases hn : v (next i) <;> simp_all
instance (v : Vertices) : Decidable (legal v) := by unfold legal; infer_instance
theorem count : (Finset.univ.filter (fun v : Vertices => legal v)).card=47 := by decide +kernel
#print axioms bridge
#print axioms count
end LeanMathProofs.Range0701_0750.N0704

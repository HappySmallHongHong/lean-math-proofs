import Mathlib.Tactic
namespace LeanMathProofs.Range0751_0800.N0800
structure WDL (α : Type*) [Lattice α] [BoundedOrder α] where
  delta : α→α
  nabla : α→α
  delta_double : ∀ x, delta (delta x) ≤ x
  delta_anti : Antitone delta
  delta_split : ∀ x y, (x ⊓ y) ⊔ (x ⊓ delta y)=x
  nabla_double : ∀ x, x ≤ nabla (nabla x)
  nabla_anti : Antitone nabla
  nabla_split : ∀ x y, (x ⊔ y) ⊓ (x ⊔ nabla y)=x
variable {α : Type*} [Lattice α] [BoundedOrder α] (A : WDL α)
theorem sup_delta (x : α) : x ⊔ A.delta x=⊤ := by
  simpa using A.delta_split ⊤ x
theorem inf_nabla (x : α) : x ⊓ A.nabla x=⊥ := by
  simpa using A.nabla_split ⊥ x
theorem nabla_le_delta (x : α) : A.nabla x ≤ A.delta x := by
  have h := A.nabla_split (A.delta x) x
  rw [sup_comm (A.delta x) x,sup_delta A x,top_inf_eq] at h
  exact sup_eq_left.mp h
theorem delta_triple (x : α) : A.delta (A.delta (A.delta x))=A.delta x :=
  le_antisymm (A.delta_double (A.delta x)) (A.delta_anti (A.delta_double x))
theorem nabla_triple (x : α) : A.nabla (A.nabla (A.nabla x))=A.nabla x :=
  le_antisymm (A.nabla_anti (A.nabla_double x)) (A.nabla_double (A.nabla x))
theorem kernel (x : α) :
    A.delta (A.delta x)≤x ∧
    A.delta (A.delta (A.delta (A.delta x)))=A.delta (A.delta x) :=
  ⟨A.delta_double x, delta_triple A (A.delta x)⟩
theorem kernel_mono : Monotone (fun x => A.delta (A.delta x)) := by
  intro x y h; exact A.delta_anti (A.delta_anti h)
theorem closure_mono : Monotone (fun x => A.nabla (A.nabla x)) := by
  intro x y h; exact A.nabla_anti (A.nabla_anti h)
theorem closure (x : α) :
    x≤A.nabla (A.nabla x) ∧
    A.nabla (A.nabla (A.nabla (A.nabla x)))=A.nabla (A.nabla x) :=
  ⟨A.nabla_double x,nabla_triple A (A.nabla x)⟩
noncomputable def delta3 (x : Fin 3) : Fin 3 := if x=⊤ then ⊥ else ⊤
noncomputable def nabla3 (x : Fin 3) : Fin 3 := if x=⊥ then ⊤ else ⊥
noncomputable def model : WDL (Fin 3) where
  delta := delta3
  nabla := nabla3
  delta_double := by decide +kernel
  delta_anti := by unfold Antitone; decide +kernel
  delta_split := by decide +kernel
  nabla_double := by decide +kernel
  nabla_anti := by unfold Antitone; decide +kernel
  nabla_split := by decide +kernel
theorem distinct_complements : model.delta 1 ≠ model.nabla 1 := by decide
#print axioms sup_delta
#print axioms inf_nabla
#print axioms nabla_le_delta
#print axioms delta_triple
#print axioms nabla_triple
#print axioms kernel
#print axioms kernel_mono
#print axioms closure_mono
#print axioms closure
#print axioms model
#print axioms distinct_complements
end LeanMathProofs.Range0751_0800.N0800

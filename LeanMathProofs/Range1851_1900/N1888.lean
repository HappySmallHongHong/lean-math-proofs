import Mathlib
/-! Knauer–Soto Gómez DML16 pp67–72 Theorem5.1, Figure5.1. Actual G(7,2) induced subgraph in Cay(C7⋊C3), exact adjacency via coordinate right multiplication; no general minimal-generating theorem. -/
namespace LeanMathProofs.Range1851_1900.N1888
def ca (u v : Fin 7 × Fin 3) : Prop :=
  (u.1=v.1 ∧ ((u.2.val+1)%3=v.2.val ∨ (v.2.val+1)%3=u.2.val)) ∨
  (u.2=v.2 ∧ ((u.1.val+2^u.2.val)%7=v.1.val ∨ (v.1.val+2^u.2.val)%7=u.1.val))
def embed (u : Fin 7 × Fin 2) : Fin 7 × Fin 3 := (u.1,⟨u.2.val,by omega⟩)
def pet (u v : Fin 7 × Fin 2) : Prop :=
  (u.1=v.1 ∧ u.2≠v.2) ∨
  (u.2=v.2 ∧ ((u.1.val+2^u.2.val)%7=v.1.val ∨ (v.1.val+2^u.2.val)%7=u.1.val))
theorem induced (u v : Fin 7 × Fin 2) : ca (embed u) (embed v) ↔ pet u v := by
  rcases u with ⟨i,j⟩;rcases v with ⟨k,l⟩
  fin_cases j <;> fin_cases l <;> simp [ca,embed,pet]
theorem injective_embed : Function.Injective embed := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  simp [embed] at h
  exact Prod.ext h.1 (Fin.ext h.2)
theorem source_relation : (2:ℕ)^3%7=1 ∧ Nat.Coprime 2 7 := by decide
#print axioms LeanMathProofs.Range1851_1900.N1888.induced
#print axioms LeanMathProofs.Range1851_1900.N1888.injective_embed
#print axioms LeanMathProofs.Range1851_1900.N1888.source_relation
end LeanMathProofs.Range1851_1900.N1888

import Mathlib
/-! JCMCC128-02, Theorems 2.5–2.6 PDF p8: actual length-three
simple coordinate walks in Q3, two coordinate-permutation classes. -/
namespace LeanMathProofs.Range1751_1800.N1790
def walk (a b c : Fin 3) : List Nat := [0,2^a.val,(2^a.val) ^^^ (2^b.val),((2^a.val) ^^^ (2^b.val)) ^^^ (2^c.val)]
theorem path_iff (a b c : Fin 3) : (walk a b c).Nodup ↔ a ≠ b ∧ b ≠ c := by fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
theorem exact_classes (a b c : Fin 3) (h : (walk a b c).Nodup) : (a=c ∧ a≠b) ∨ (a≠b ∧ b≠c ∧ a≠c) := by
  have hh := (path_iff a b c).mp h
  by_cases e : a=c
  · exact Or.inl ⟨e,hh.1⟩
  · exact Or.inr ⟨hh.1,hh.2,e⟩
theorem permutation_invariance {α : Type*} (f : Fin 3 → α) (hf : Function.Injective f) (a _b c : Fin 3) :
    f a = f c ↔ a=c := ⟨fun h => hf h,congrArg f⟩
def triples : List (Fin 3 × Fin 3 × Fin 3) := (List.finRange 3).flatMap fun a => (List.finRange 3).flatMap fun b => (List.finRange 3).map fun c => (a,b,c)
theorem class_counts : ((triples.filter fun (a,b,c) => decide ((walk a b c).Nodup ∧ a=c)).length = 6) ∧
  ((triples.filter fun (a,b,c) => decide ((walk a b c).Nodup ∧ a≠c)).length = 6) := by decide
def rename (a b x : Fin 3) : Fin 3 := if x=a then 0 else if x=b then 1 else 2
theorem rename_inj (a b : Fin 3) (h : a≠b) : Function.Injective (rename a b) := by
  intro x y hxy
  fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;> simp [rename] at *
theorem orbit_representative (a b c : Fin 3) (h : (walk a b c).Nodup) :
    ∃ f : Fin 3 → Fin 3, Function.Bijective f ∧ f a=0 ∧ f b=1 ∧ f c=(if a=c then 0 else 2) := by
  have hh := (path_iff a b c).mp h
  have hi := rename_inj a b hh.1
  refine ⟨rename a b,⟨hi,Finite.injective_iff_surjective.mp hi⟩,?_⟩
  refine ⟨by simp [rename],by simp [rename,Ne.symm hh.1],?_⟩
  by_cases hc : a=c
  · subst c; simp [rename]
  · simp [rename,hc,Ne.symm hc,Ne.symm hh.2]
#print axioms LeanMathProofs.Range1751_1800.N1790.path_iff
#print axioms LeanMathProofs.Range1751_1800.N1790.exact_classes
#print axioms LeanMathProofs.Range1751_1800.N1790.permutation_invariance
#print axioms LeanMathProofs.Range1751_1800.N1790.class_counts
#print axioms LeanMathProofs.Range1751_1800.N1790.rename_inj
#print axioms LeanMathProofs.Range1751_1800.N1790.orbit_representative
end LeanMathProofs.Range1751_1800.N1790

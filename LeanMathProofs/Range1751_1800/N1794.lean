import Mathlib
/-! Beasley JCMCC128-03 Lemma 2.4 PDF p3.
K4 edge permutation preserving triangle sets preserves 2-stars;
the actual finite edge-incidence equivalence, conditional on the
source earlier edge-bijection and triangle-preservation hypotheses. -/
namespace LeanMathProofs.Range1751_1800.N1794
def ends (e : Fin 6) : Fin 4 × Fin 4 := ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)] e
def touches (a b : Fin 6) : Prop := a≠b ∧ let x := ends a; let y := ends b; x.1=y.1 ∨ x.1=y.2 ∨ x.2=y.1 ∨ x.2=y.2
def triangle (a b c : Fin 6) : Prop := a≠b ∧ b≠c ∧ a≠c ∧
  let vs := [ (ends a).1,(ends a).2,(ends b).1,(ends b).2,(ends c).1,(ends c).2]
  vs.toFinset.card=3
instance (a b : Fin 6) : Decidable (touches a b) := by unfold touches; infer_instance
instance (a b c : Fin 6) : Decidable (triangle a b c) := by unfold triangle; infer_instance
theorem stars_iff (a b : Fin 6) : touches a b ↔ ∃ c : Fin 6, triangle a b c := by
  fin_cases a <;> fin_cases b <;> decide
theorem star_preservation (f : Fin 6 → Fin 6) (h : ∀ a b c, triangle a b c → triangle (f a) (f b) (f c)) :
    ∀ a b, touches a b → touches (f a) (f b) := by
  intro a b hab
  obtain ⟨c,hc⟩ := (stars_iff a b).mp hab
  exact (stars_iff (f a) (f b)).mpr ⟨f c,h a b c hc⟩
theorem witness : touches 0 1 ∧ ¬touches 0 5 := by decide
#print axioms LeanMathProofs.Range1751_1800.N1794.stars_iff
#print axioms LeanMathProofs.Range1751_1800.N1794.star_preservation
#print axioms LeanMathProofs.Range1751_1800.N1794.witness
end LeanMathProofs.Range1751_1800.N1794

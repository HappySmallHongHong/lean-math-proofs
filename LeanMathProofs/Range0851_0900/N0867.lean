import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Basic
/-! Bang-Jensen and Huang, Quasi-transitive digraphs,
J. Graph Theory 20 (1995) 141–161, https://doi.org/10.1002/jgt.3190200205.
Bang-Jensen and Gutin, Digraphs, §2.7 definition/shortest-path local
property. Quasi-transitivity means the endpoints of every directed
two-path with distinct vertices are adjacent in at least one direction. -/
namespace LeanMathProofs.Range0851_0900.N0867
variable {V : Type*} (A : V→V→Prop)
structure IsQuasiTransitive : Prop where
  nonempty : Nonempty V
  loopless : ∀ x, ¬ A x x
  quasi : ∀ x y z, x≠y → y≠z → x≠z → A x y → A y z → A x z ∨ A z x

theorem transitive_of_no_short_cycle (h : IsQuasiTransitive A)
    (h2 : ∀ x y, A x y → ¬ A y x)
    (h3 : ∀ x y z, A x y → A y z → ¬ A z x) :
    ∀ x y z, A x y → A y z → A x z := by
  intro x y z hxy hyz
  have hne1 : x≠y := fun he => h.loopless x (he.symm ▸ hxy)
  have hne2 : y≠z := fun he => h.loopless y (he.symm ▸ hyz)
  have hne3 : x≠z := fun he => h2 x y hxy (he.symm ▸ hyz)
  exact (h.quasi x y z hne1 hne2 hne3 hxy hyz).resolve_right (h3 x y z hxy hyz)

-- Minimal three-path case of the source's short-path structural property:
-- if shortcuts are absent, the two internal backward arcs exist and
-- there is a reverse three-path using the same internal vertices.
theorem reverse_three_path (h : IsQuasiTransitive A) (a b c d : V)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) (hbd : b≠d) (hcd : c≠d)
    (h1 : A a b) (h2 : A b c) (h3 : A c d)
    (hs1 : ¬ A a c) (hs2 : ¬ A b d) :
    A c a ∧ A d b ∧ A b c := by
  exact ⟨(h.quasi a b c hab hbc hac h1 h2).resolve_left hs1,
    (h.quasi b c d hbc hcd hbd h2 h3).resolve_left hs2,h2⟩

-- Blow up one vertex of the directed 3-cycle into an independent pair.
def cls (p : Fin 4) : ℕ := min p.val 2
def modelA (p q : Fin 4) : Prop := (cls p+1)%3=cls q
set_option synthInstance.maxSize 4096 in
theorem model : IsQuasiTransitive modelA where
  nonempty := ⟨0⟩
  loopless := by unfold modelA cls; decide
  quasi := by unfold modelA cls; decide
theorem not_semicomplete : ¬ modelA 2 3 ∧ ¬ modelA 3 2 := by unfold modelA cls; decide
theorem not_transitive : modelA 0 1 ∧ modelA 1 2 ∧ ¬ modelA 0 2 := by unfold modelA cls; decide
#print axioms transitive_of_no_short_cycle
#print axioms reverse_three_path
#print axioms model
#print axioms not_semicomplete
#print axioms not_transitive
end LeanMathProofs.Range0851_0900.N0867

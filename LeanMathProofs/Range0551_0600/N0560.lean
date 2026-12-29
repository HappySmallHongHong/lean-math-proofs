import Lean
/-! Böcker–Dress symbolic ultrametrics, Hellmuth et al., Orthology
Relations, Symbolic Ultrametrics, and Cographs,
https://www.uni-greifswald.de/storages/uni-greifswald/fakultaet/mnf/mathinf/hellmuth/preprint/preprint-OrthoCographSymUmetric.pdf#page=5 .
Unordered symbolic colors, not an ordered numeric ultrametric.
Derive induced P4 exclusion of every non-diagonal color graph. -/
namespace LeanMathProofs.Range0551_0600.N0560
abbrev different4 {A : Type} (a b c d : A) := a≠b∧a≠c∧a≠d∧b≠c∧b≠d∧c≠d
structure SU (X M : Type) where
  δ : X→X→Option M
  diagonal : ∀ x y,δ x y=none↔x=y
  symmetric : ∀ x y,δ x y=δ y x
  triangle : ∀ x y z,δ x y=δ x z∨δ x y=δ y z∨δ x z=δ y z
  forbidden : ∀ x y u v,different4 x y u v →
    δ x y=δ y u→δ y u=δ u v→δ x u=δ x v→δ x v=δ y v→δ x y=δ x u
variable {X M : Type} (D : SU X M)
theorem noInducedP4 (a b c d : X) (h : different4 a b c d)
    (h1 : D.δ a b=D.δ b c) (h2 : D.δ b c=D.δ c d)
    (n1 : D.δ a c≠D.δ a b) (n2 : D.δ a d≠D.δ a b) (n3 : D.δ b d≠D.δ a b) : False := by
  have e1 : D.δ a c=D.δ a d := by
    rcases D.triangle a c d with k|k|k
    · exact k
    · exact False.elim (n1 (k.trans (h1.trans h2).symm))
    · exact False.elim (n2 (k.trans (h1.trans h2).symm))
  have e2 : D.δ a d=D.δ b d := by
    rcases D.triangle a b d with k|k|k
    · exact False.elim (n2 k.symm)
    · exact False.elim (n3 k.symm)
    · exact k
  exact n1 (D.forbidden a b c d h h1 h2 e1 e2).symm
abbrev color (x y : Fin 4) : Option Bool := if x=y then none else some ((decide (x.val<2)) == (decide (y.val<2)))
def model : SU (Fin 4) Bool where
  δ:=color
  diagonal:=by decide
  symmetric:=by decide
  triangle:=by decide
  forbidden:=by decide
#print axioms noInducedP4
#print axioms model
end LeanMathProofs.Range0551_0600.N0560

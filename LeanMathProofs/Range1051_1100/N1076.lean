import Mathlib.Tactic
/-! Compatible lattice tolerances, source: G. Czédli's tolerance factor lattice
construction and weak ordered relations (2021), DOI 10.1007/s00012-021-00712-x,
Section 2. Blocks are maximal cliques, not mere neighborhoods. -/
namespace LeanMathProofs.Range1051_1100.N1076
structure Tolerance (L : Type*) [Lattice L] where
  R : L → L → Prop
  refl : ∀ x, R x x
  symm : ∀ {x y},R x y → R y x
  inf : ∀ {x y z w}, R x y → R z w → R (x⊓z) (y⊓w)
  sup : ∀ {x y z w}, R x y → R z w → R (x⊔z) (y⊔w)
variable {L : Type*} [Lattice L]
def Clique (T:Tolerance L) (S:Set L) := ∀ x∈S,∀ y∈S,T.R x y
def Block (T:Tolerance L) (S:Set L) :=
  Clique T S ∧ ∀ U : Set L, S⊆U → Clique T U → U⊆S
theorem block_convex (T:Tolerance L) {S:Set L} (h:Block T S)
    {a b z:L} (ha:a∈S) (hb:b∈S) (haz:a≤z) (hzb:z≤b) : z∈S := by
  apply h.2 (insert z S) (by intro x hx; exact Or.inr hx) _ (Or.inl rfl)
  intro x hx y hy
  rcases hx with rfl|hx <;> rcases hy with rfl|hy
  · exact T.refl _
  · have A:=T.sup (h.1 a ha y hy) (T.refl x)
    have B:=T.inf A (h.1 b hb y hy)
    rw [sup_eq_right.mpr haz,inf_eq_left.mpr hzb,inf_eq_right.mpr le_sup_left] at B
    exact B
  · have A:=T.sup (h.1 a ha x hx) (T.refl y)
    have B:=T.inf A (h.1 b hb x hx)
    rw [sup_eq_right.mpr haz,inf_eq_left.mpr hzb,inf_eq_right.mpr le_sup_left] at B
    exact T.symm B
  · exact h.1 x hx y hy
theorem block_inf (T:Tolerance L) {S:Set L} (h:Block T S) {a b:L}
    (ha:a∈S) (hb:b∈S) : a⊓b∈S := by
  apply h.2 (insert (a⊓b) S) (by intro x hx;exact Or.inr hx) _ (Or.inl rfl)
  intro x hx y hy
  rcases hx with rfl|hx <;> rcases hy with rfl|hy
  · exact T.refl _
  · simpa using T.inf (h.1 a ha y hy) (h.1 b hb y hy)
  · exact T.symm (by simpa using T.inf (h.1 a ha x hx) (h.1 b hb x hx))
  · exact h.1 x hx y hy
theorem block_sup (T:Tolerance L) {S:Set L} (h:Block T S) {a b:L}
    (ha:a∈S) (hb:b∈S) : a⊔b∈S := by
  apply h.2 (insert (a⊔b) S) (by intro x hx;exact Or.inr hx) _ (Or.inl rfl)
  intro x hx y hy
  rcases hx with rfl|hx <;> rcases hy with rfl|hy
  · exact T.refl _
  · simpa using T.sup (h.1 a ha y hy) (h.1 b hb y hy)
  · exact T.symm (by simpa using T.sup (h.1 a ha x hx) (h.1 b hb x hx))
  · exact h.1 x hx y hy
def near (x y:Fin 3) : Prop := x.val≤y.val+1 ∧ y.val≤x.val+1
instance (x y:Fin 3) : Decidable (near x y) := inferInstanceAs (Decidable (_∧_))
def sample : Tolerance (Fin 3) where
  R:=near
  refl:=by decide
  symm:=by decide
  inf:=by decide
  sup:=by decide
theorem sample_not_transitive : sample.R 0 1 ∧ sample.R 1 2 ∧ ¬ sample.R 0 2 := by change near 0 1 ∧ near 1 2 ∧ ¬near 0 2; decide
#print axioms block_convex
#print axioms block_inf
#print axioms block_sup
#print axioms sample
#print axioms sample_not_transitive
end LeanMathProofs.Range1051_1100.N1076

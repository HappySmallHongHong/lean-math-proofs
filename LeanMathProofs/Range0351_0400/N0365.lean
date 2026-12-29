import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Data.Set.Lattice
import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.NormNum
/-! Fixed-parameter fuzzy soft topology (lattice-valued formulation),
see https://www.sciopen.com/article/10.3934/math.2023535 , Definition 11.
Fuzzy soft sets are membership functions of parameter and universe point.
A topology contains bottom/top, finite meets, and arbitrary joins.
The interior is the largest open membership function bounded by a given one.
-/
namespace LeanMathProofs.Range0351_0400.N0365
abbrev FS (E X L : Type) := E → X → L
structure FST (E X L : Type) [CompleteLattice L] where
  nonemptyE : Nonempty E
  nonemptyX : Nonempty X
  isOpen : FS E X L → Prop
  botOpen : isOpen ⊥
  topOpen : isOpen ⊤
  infOpen : ∀ a b, isOpen a → isOpen b → isOpen (a⊓b)
  supOpen : ∀ S : Set (FS E X L), (∀ a∈S, isOpen a) → isOpen (sSup S)

variable {E X L : Type} [CompleteLattice L] (T : FST E X L)
def interior (a : FS E X L) := sSup {b : FS E X L | T.isOpen b ∧ b≤a}

theorem interiorOpen (a : FS E X L) : T.isOpen (interior T a) := by
  exact T.supOpen _ (fun _ h => h.1)

theorem interiorLe (a : FS E X L) : interior T a≤a := by
  exact sSup_le (fun b hb => hb.2)

theorem greatest (a b : FS E X L) (hopen : T.isOpen b) (h : b≤a) :
    b≤interior T a := le_sSup ⟨hopen,h⟩

theorem interiorIdempotent (a : FS E X L) : interior T (interior T a)=interior T a :=
  le_antisymm (interiorLe T _) (greatest T _ _ (interiorOpen T _) le_rfl)

theorem interiorMeet (a b : FS E X L) :
    interior T (a⊓b)=interior T a⊓interior T b := by
  apply le_antisymm
  · apply le_inf
    · exact greatest T _ _ (interiorOpen T _) ((interiorLe T _).trans inf_le_left)
    · exact greatest T _ _ (interiorOpen T _) ((interiorLe T _).trans inf_le_right)
  · apply greatest T _ _ (T.infOpen _ _ (interiorOpen T _) (interiorOpen T _))
    exact inf_le_inf (interiorLe T _) (interiorLe T _)

local instance : Fact ((0:ℝ) ≤ 1) := ⟨by norm_num⟩

noncomputable def model : FST Bool Bool (Set.Icc (0:ℝ) 1) where
  nonemptyE := ⟨false⟩
  nonemptyX := ⟨false⟩
  isOpen := fun _ => True
  botOpen := trivial
  topOpen := trivial
  infOpen := by intros; trivial
  supOpen := by intros; trivial

#print axioms interiorOpen
#print axioms interiorLe
#print axioms interiorIdempotent
#print axioms interiorMeet
#print axioms model
end LeanMathProofs.Range0351_0400.N0365

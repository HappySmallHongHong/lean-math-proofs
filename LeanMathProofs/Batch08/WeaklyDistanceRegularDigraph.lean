import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
/-! Weak directed distance-regularity via intersection parameters,
see Comellas et al., https://web.mat.upc.edu/francesc.comellas/old-files/wdrd/wdrd-web.html .
Finite strongly connected directed graph represented by its shortest-path
distance (separation, triangle and shortest-path step). -/
namespace Batch08.WeaklyDistanceRegularDigraph
open Finset
def count {V : Type} [Fintype V] (d : V→V→Nat) (x y : V) (i j : Nat) :=
  ((univ : Finset V).filter (fun z=>d x z=i ∧ d z y=j)).card
structure DR (V : Type) [Fintype V] where
  inhabited : Nonempty V
  d : V→V→Nat
  sep : ∀ x y, d x y=0 ↔ x=y
  tri : ∀ x y z, d x z≤d x y+d y z
  step : ∀ x y, x≠y → ∃ z, d x z=1 ∧ d z y+1=d x y
  reg : ∀ x y u v i j, d x y=d u v → count d x y i j=count d u v i j
variable {V : Type} [Fintype V] (D : DR V)
theorem noShorter (x y : V) (i j : Nat) (h : i+j<D.d x y) : count D.d x y i j=0 := by
  unfold count
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro z _ hz
  have ht := D.tri x z y
  omega
theorem twoStepRegular (x y u v : V) (h : D.d x y=D.d u v) :
    count D.d x y 1 1=count D.d u v 1 1 := D.reg x y u v 1 1 h
def cyc (x y : Fin 3) : Nat := (y.val+3-x.val)%3
theorem finiteReg : ∀ x y u v : Fin 3, ∀ i j : Fin 3, cyc x y=cyc u v → count cyc x y i.val j.val=count cyc u v i.val j.val := by decide
def model : DR (Fin 3) where
  inhabited := ⟨0⟩
  d := cyc
  sep := by decide
  tri := by decide
  step := by decide
  reg := by
    intro x y u v i j h
    by_cases hi : i<3
    · by_cases hj : j<3
      · exact finiteReg x y u v ⟨i,hi⟩ ⟨j,hj⟩ h
      · have e (p q : Fin 3) : count cyc p q i j=0 := by
          unfold count; apply Finset.card_eq_zero.mpr; apply Finset.filter_eq_empty_iff.mpr
          intro z _ hz
          have hh : cyc z q<3 := Nat.mod_lt _ (by decide)
          omega
        rw [e,e]
    · have e (p q : Fin 3) : count cyc p q i j=0 := by
        unfold count; apply Finset.card_eq_zero.mpr; apply Finset.filter_eq_empty_iff.mpr
        intro z _ hz
        have hh : cyc p z<3 := Nat.mod_lt _ (by decide)
        omega
      rw [e,e]
#print axioms noShorter
#print axioms twoStepRegular
#print axioms model
end Batch08.WeaklyDistanceRegularDigraph

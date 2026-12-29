import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace LeanMathProofs.Range0601_0650.N0638
variable {α : Type*}
def Bplus (B : α → α → α → Prop) (x y z u : α) :=
  B x y z ∧ B x y u ∧ B x z u ∧ B y z u
def Collinear (B : α → α → α → Prop) (x y z : α) :=
  B x y z ∨ B x z y ∨ B y x z
def Median (B : α → α → α → Prop) (x y z w : α) :=
  B x w y ∧ B y w z ∧ B x w z
structure IsQuasiTree (B : α → α → α → Prop) : Prop where
  three : ∃ a b c : α, a ≠ b ∧ a ≠ c ∧ b ≠ c
  a1 : ∀ x y z, B x y z → x ≠ y ∧ x ≠ z ∧ y ≠ z
  a2 : ∀ x y z, B x y z → B z y x
  a3 : ∀ x y z, B x y z → ¬ B x z y
  a4 : ∀ x y z u, B x y z → B y z u → Bplus B x y z u
  a5 : ∀ x y z u, B x y z → B x u y → Bplus B x u y z
  a6 : ∀ x y z u, B x y z → B x u z →
    y = u ∨ Bplus B x u y z ∨ Bplus B x y u z
  a7 : ∀ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z →
    Collinear B x y z ∨ ∃ w, Median B x y z w

private theorem ordered_medians_impossible {B : α → α → α → Prop} (h : IsQuasiTree B)
    {x y z w v : α} (hw : Median B x y z w) (hv : Median B x y z v)
    (ho : Bplus B x v w y) : False := by
  have hvw : B v w z := (h.a5 x w z v hw.2.2 ho.1).2.2.2
  have hwv : B w v z := (h.a5 y v z w hv.2.1 (h.a2 v w y ho.2.2.2)).2.2.2
  exact h.a3 z w v (h.a2 v w z hvw) (h.a2 w v z hwv)

theorem median_unique {B : α → α → α → Prop} (h : IsQuasiTree B)
    {x y z w v : α} (hw : Median B x y z w) (hv : Median B x y z v) : w = v := by
  rcases h.a6 x w y v hw.1 hv.1 with he | ho | ho
  · exact he
  · exact False.elim (ordered_medians_impossible h hw hv ho)
  · exact False.elim (ordered_medians_impossible h hv hw ho)

theorem noncollinear_unique_median {B : α → α → α → Prop} (h : IsQuasiTree B)
    {x y z : α} (hd : x ≠ y ∧ x ≠ z ∧ y ≠ z) (hn : ¬ Collinear B x y z) :
    ∃! w, Median B x y z w := by
  rcases h.a7 x y z hd with hc | ⟨w, hw⟩
  · exact False.elim (hn hc)
  · exact ⟨w, hw, fun v hv => median_unique h hv hw⟩

def star (a b c : Fin 4) : Prop := b = 0 ∧ a ≠ 0 ∧ c ≠ 0 ∧ a ≠ c

theorem star_model : IsQuasiTree star where
  three := ⟨0, 1, 2, by decide⟩
  a1 := by unfold star; decide
  a2 := by unfold star; decide
  a3 := by unfold star; decide
  a4 := by intro x; fin_cases x <;> unfold Bplus star <;> decide
  a5 := by unfold Bplus star; decide
  a6 := by intro x; fin_cases x <;> unfold Bplus star <;> decide
  a7 := by unfold Collinear Median star; decide

theorem star_leaves : ¬ Collinear star 1 2 3 ∧ Median star 1 2 3 0 := by
  unfold Collinear Median star
  decide

#print axioms median_unique
#print axioms noncollinear_unique_median
#print axioms star_model
#print axioms star_leaves
end LeanMathProofs.Range0601_0650.N0638

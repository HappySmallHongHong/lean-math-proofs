import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic
/-! Andy Liu, Heaven and Earth, Mathematics Competitions 25(2) (2012),
Heavenly 17, p14. https://www.wfnmc.org/Journal%202012%202.pdf#page=18
Rank 0 means the greatest hours or income; a permutation models distinct ranks.
Both claims have the same truth value for every inhabitant. -/
namespace LeanMathProofs.Range1001_1050.N1014
def Fits {n : ℕ} (work money : Fin n ≃ Fin n) : Prop :=
  ∀ i, (work i).val < 10 ↔ 100 ≤ (money i).val
theorem unique {n : ℕ} (hn : 0<n) (work money : Fin n ≃ Fin n)
    (h : Fits work money) : n=110 := by
  let g := work.symm.trans money
  have hg (j : Fin n) : j.val < 10 ↔ 100 ≤ (g j).val := by
    simpa [g] using h (work.symm j)
  let e : Fin (min n 10) ≃ Fin (n-100) :=
    { toFun := fun j =>
        let a : Fin n := ⟨j.val, lt_of_lt_of_le j.isLt (Nat.min_le_left _ _)⟩
        ⟨(g a).val - 100, by
          have hh := (hg a).mp (lt_of_lt_of_le j.isLt (Nat.min_le_right _ _))
          have hb := (g a).isLt
          omega⟩
      invFun := fun k =>
        let b : Fin n := ⟨k.val+100,by have hk:=k.isLt; omega⟩
        ⟨(g.symm b).val,by
          have hh : 100 ≤ (g (g.symm b)).val := by simp [b]
          have ha := (hg (g.symm b)).mpr hh
          exact lt_min (g.symm b).isLt ha⟩
      left_inv := by
        intro j
        let a : Fin n := ⟨j.val,lt_of_lt_of_le j.isLt (Nat.min_le_left _ _)⟩
        have hh := (hg a).mp (lt_of_lt_of_le j.isLt (Nat.min_le_right _ _))
        have he : (⟨(g a).val - 100 + 100, by have hb := (g a).isLt; omega⟩ : Fin n) = g a := by
          apply Fin.ext; simp only; omega
        apply Fin.ext
        change (g.symm ⟨(g a).val - 100 + 100, _⟩).val = j.val
        rw [he,g.symm_apply_apply]
      right_inv := by
        intro k
        let b : Fin n := ⟨k.val+100,by have hk:=k.isLt; omega⟩
        apply Fin.ext
        change (g (g.symm b)).val - 100 = k.val
        rw [g.apply_symm_apply]
        simp [b] }
  have hc := Fintype.card_congr e
  simp only [Fintype.card_fin] at hc
  omega
theorem attainable : Fits (Equiv.refl (Fin 110)) Fin.revPerm := by
  intro i
  change i.val < 10 ↔ 100 ≤ i.rev.val
  rw [Fin.val_rev]
  omega
#print axioms unique
#print axioms attainable
end LeanMathProofs.Range1001_1050.N1014

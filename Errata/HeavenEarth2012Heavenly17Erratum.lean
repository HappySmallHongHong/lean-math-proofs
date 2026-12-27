import Mathlib.Data.Fin.Rev
import Mathlib.Tactic
/-! Source: Andy Liu, Heaven and Earth, Mathematics Competitions 25(2)
(2012), Heavenly 17, printed p30, PDF p34.
https://www.wfnmc.org/Journal%202012%202.pdf#page=34
The printed existence example orders hours and income in the same way.
This fails: at rank 0 the hours claim is true but income claim false.
Reversing one ordering gives a valid example. -/
namespace HeavenEarth2012Heavenly17Erratum
def Fits (work money : Fin 110 ≃ Fin 110) : Prop :=
  ∀ i, (work i).val <10 ↔ 100 ≤ (money i).val
theorem same_order_impossible (rank : Fin 110 ≃ Fin 110) : ¬ Fits rank rank := by
  intro h
  have bad := h (rank.symm 0)
  rw [rank.apply_symm_apply] at bad
  norm_num at bad
theorem repaired : Fits (Equiv.refl (Fin 110)) Fin.revPerm := by
  intro i
  change i.val <10 ↔ 100 ≤ i.rev.val
  rw [Fin.val_rev]
  omega
#print axioms same_order_impossible
#print axioms repaired
end HeavenEarth2012Heavenly17Erratum

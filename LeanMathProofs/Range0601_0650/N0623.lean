import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace LeanMathProofs.Range0601_0650.N0623
variable {α : Type*}
structure IsDSet (D : α → α → α → α → Prop) : Prop where
  d1 : ∀ w x y z, D w x y z → D x w y z ∧ D y z w x
  d2 : ∀ w x y z, D w x y z → ¬ D w y x z
  d3 : ∀ w x y z, D w x y z → ∀ v, D v x y z ∨ D w x y v
  d4 : ∀ w x y, w ≠ y → x ≠ y → D w x y y

private theorem last_swap {D : α → α → α → α → Prop} (h : IsDSet D)
    {w x y z : α} (hd : D w x y z) : D w x z y :=
  (h.d1 z y w x (h.d1 y z w x (h.d1 w x y z hd).2).1).2

-- Fact 2.3, Estrada–Goodrick: separation transitivity.
theorem transitivity {D : α → α → α → α → Prop} (h : IsDSet D)
    {a b x y z : α} (hxy : D a b x y) (hyz : D a b y z) : D a b x z := by
  by_contra hn
  have hzb : D z b x y := (h.d3 a b x y hxy z).resolve_right hn
  have hzx : ¬ D a b z x := fun hz => hn (last_swap h hz)
  have hxb : D x b z y := (h.d3 a b z y (last_swap h hyz) x).resolve_right hzx
  have hxybz : D x y b z := last_swap h (h.d1 z b x y hzb).2
  exact h.d2 x y b z hxybz (last_swap h hxb)

def split (w x y z : Fin 4) : Prop :=
  (w = x ∧ w ≠ y ∧ w ≠ z) ∨ (y = z ∧ y ≠ w ∧ y ≠ x) ∨
  (w < 2 ∧ x < 2 ∧ 2 ≤ y ∧ 2 ≤ z) ∨
  (2 ≤ w ∧ 2 ≤ x ∧ y < 2 ∧ z < 2)

theorem split_model : IsDSet split where
  d1 := by intro w; fin_cases w <;> unfold split <;> decide
  d2 := by intro w; fin_cases w <;> unfold split <;> decide
  d3 := by intro w x; fin_cases w <;> fin_cases x <;> unfold split <;> decide
  d4 := by intro w; fin_cases w <;> unfold split <;> decide

theorem genuine_split : split 0 1 2 3 ∧ ¬ split 0 2 1 3 := by
  unfold split
  decide

#print axioms transitivity
#print axioms split_model
#print axioms genuine_split
end LeanMathProofs.Range0601_0650.N0623

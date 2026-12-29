import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
/- Source: https://www.sciencedirect.com/science/article/pii/S0362546X09006166
Chistyakov finite-valued metric modular axioms. Derive parameter
monotonicity from the modular triangle, concrete constant-in-parameter model. -/
namespace LeanMathProofs.Range0101_0150.N0126
structure MM (α : Type) where
  w : ℝ → α → α → ℝ
  nonneg : ∀ t x y, 0 < t → 0 ≤ w t x y
  sep : ∀ x y, (∀ t, 0 < t → w t x y = 0) ↔ x=y
  symm : ∀ t x y, 0 < t → w t x y = w t y x
  triangle : ∀ t s x y z, 0 < t → 0 < s → w (t+s) x y ≤ w t x z + w s y z
theorem paramMono {α} (M : MM α) (t s : ℝ) (x y : α) (ht : 0<t) (hs : t<s) :
    M.w s x y ≤ M.w t x y := by
  have hp : 0<s-t := sub_pos.mpr hs
  have hz := (M.sep y y).mpr rfl (s-t) hp
  have h := M.triangle t (s-t) x y y ht hp
  rw [hz,add_zero,show t+(s-t)=s by linarith] at h
  exact h
def discrete (x y : Bool) : ℝ := if x=y then 0 else 1
def witness : MM Bool where
  w _ x y := discrete x y
  nonneg := by intro t x y ht; cases x <;> cases y <;> norm_num [discrete]
  sep := by
    intro x y
    cases x <;> cases y <;> simp [discrete]
    · exact ⟨1,by norm_num⟩
    · exact ⟨1,by norm_num⟩
  symm := by intro t x y ht; cases x <;> cases y <;> norm_num [discrete]
  triangle := by intro t s x y z ht hs; cases x <;> cases y <;> cases z <;> norm_num [discrete]
#print axioms paramMono
#print axioms witness
end LeanMathProofs.Range0101_0150.N0126

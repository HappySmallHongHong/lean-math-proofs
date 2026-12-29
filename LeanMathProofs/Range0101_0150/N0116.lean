import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.NormNum
/- Source: https://mdpi-res.com/bookfiles/book/2087/Fixed_Point_Theory_and_Related_Topics.pdf#page=163
George–Veeramani fuzzy metrics specialized to continuous minimum t-norm.
Derive time-monotonicity, supply model with constant time profile. -/
namespace LeanMathProofs.Range0101_0150.N0116
structure FM (α : Type) where
  m : ℝ → α → α → ℝ
  pos : ∀ t x y, 0<t → 0<m t x y
  bound : ∀ t x y, 0<t → m t x y ≤ 1
  sep : ∀ t x y, 0<t → (m t x y = 1 ↔ x=y)
  symm : ∀ t x y, 0<t → m t x y = m t y x
  tri : ∀ t s x y z, 0<t → 0<s → min (m t x y) (m s y z) ≤ m (t+s) x z
  cont : ∀ x y, ContinuousOn (fun t => m t x y) (Set.Ioi 0)
theorem paramMono {α} (F : FM α) (s t : ℝ) (x y : α) (hs : 0<s) (hst : s<t) :
    F.m s x y ≤ F.m t x y := by
  have hpos : 0<t-s := sub_pos.mpr hst
  have hone := (F.sep (t-s) y y hpos).mpr rfl
  have h := F.tri s (t-s) x y y hs hpos
  rw [hone,min_eq_left (F.bound s x y hs),show s+(t-s)=t by rw [add_comm, sub_add_cancel]] at h
  exact h
noncomputable def val (x y : Bool) : ℝ := if x=y then 1 else 1/2
noncomputable def witness : FM Bool where
  m _ x y := val x y
  pos := by intro t x y ht; cases x <;> cases y <;> norm_num [val]
  bound := by intro t x y ht; cases x <;> cases y <;> norm_num [val]
  sep := by intro t x y ht; cases x <;> cases y <;> norm_num [val]
  symm := by intro t x y ht; cases x <;> cases y <;> norm_num [val]
  tri := by intro t s x y z ht hs; cases x <;> cases y <;> cases z <;> norm_num [val,min_def]
  cont := by intro x y; exact continuous_const.continuousOn
#print axioms paramMono
#print axioms witness
end LeanMathProofs.Range0101_0150.N0116

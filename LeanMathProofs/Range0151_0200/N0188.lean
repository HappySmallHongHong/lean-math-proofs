import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
/- Source: https://www.mdpi.com/2075-1680/10/4/272 (overlap and grouping functions).
For a continuous overlap function on the unit square, prove its complement-dual
satisfies both grouping boundary characterizations and monotonicity. -/
namespace LeanMathProofs.Range0151_0200.N0188
def U (x : ℝ) := 0≤x ∧ x≤1
structure Ovl where
  O : ℝ → ℝ → ℝ
  bounded : ∀ x y, U x → U y → U (O x y)
  symm : ∀ x y, U x → U y → O x y = O y x
  zero : ∀ x y, U x → U y → (O x y=0 ↔ x=0 ∨ y=0)
  one : ∀ x y, U x → U y → (O x y=1 ↔ x=1 ∧ y=1)
  mono : ∀ a b c d, U a → U b → U c → U d → a≤c → b≤d → O a b ≤ O c d
  continuous : ContinuousOn (fun p : ℝ×ℝ => O p.1 p.2) {p | U p.1 ∧ U p.2}
def dual (F : Ovl) (x y : ℝ) := 1-F.O (1-x) (1-y)
theorem compU (x : ℝ) (h : U x) : U (1-x) := by
  unfold U at *; constructor <;> linarith [h.1,h.2]
theorem dualZero (F : Ovl) (x y : ℝ) (hx : U x) (hy : U y) :
    dual F x y=0 ↔ x=0 ∧ y=0 := by
  unfold dual
  rw [sub_eq_zero,eq_comm (a := 1), F.one _ _ (compU x hx) (compU y hy)]
  constructor
  · intro h; exact ⟨by linarith [h.1],by linarith [h.2]⟩
  · intro h; exact ⟨by linarith [h.1],by linarith [h.2]⟩
theorem dualOne (F : Ovl) (x y : ℝ) (hx : U x) (hy : U y) :
    dual F x y=1 ↔ x=1 ∨ y=1 := by
  unfold dual
  have h : (1-F.O (1-x) (1-y)=1) ↔ F.O (1-x) (1-y)=0 := by constructor <;> intro h <;> linarith
  rw [h,F.zero _ _ (compU x hx) (compU y hy)]
  constructor
  · intro h; exact h.elim (fun h => Or.inl (by linarith)) (fun h => Or.inr (by linarith))
  · intro h; exact h.elim (fun h => Or.inl (by linarith)) (fun h => Or.inr (by linarith))
theorem dualMono (F : Ovl) (a b c d : ℝ) (ha : U a) (hb : U b) (hc : U c) (hd : U d)
    (h1 : a≤c) (h2 : b≤d) : dual F a b ≤ dual F c d := by
  have h := F.mono (1-c) (1-d) (1-a) (1-b) (compU c hc) (compU d hd) (compU a ha) (compU b hb) (by linarith) (by linarith)
  unfold dual; linarith
noncomputable def witness : Ovl where
  O := min
  bounded := by intro x y hx hy; exact ⟨le_min hx.1 hy.1,le_trans (min_le_left _ _) hx.2⟩
  symm := by intros; exact min_comm _ _
  zero := by
    intro x y hx hy
    by_cases h : x≤y
    · rw [min_eq_left h]
      exact ⟨Or.inl,fun e => e.elim id (fun he => by linarith [hx.1])⟩
    · have hh : y≤x := le_of_not_ge h
      rw [min_eq_right hh]
      exact ⟨Or.inr,fun e => e.elim (fun he => by linarith [hy.1]) id⟩
  one := by
    intro x y hx hy
    constructor
    · intro h
      have h1 := min_le_left x y
      have h2 := min_le_right x y
      exact ⟨by linarith [hx.2],by linarith [hy.2]⟩
    · intro h; rw [h.1,h.2,min_self]
  mono := by intro a b c d ha hb hc hd h1 h2; exact min_le_min h1 h2
  continuous := (continuous_fst.min continuous_snd).continuousOn
#print axioms dualZero
#print axioms dualOne
#print axioms dualMono
#print axioms witness
end LeanMathProofs.Range0151_0200.N0188

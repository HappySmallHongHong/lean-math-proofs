import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Instances.Real.Lemmas
/-! Stovall, Equal sacrifice taxation, Games Econ. Behav.121 (2020),
§3, definition of ES^U (author manuscript p.8):
https://brightspotcdn.byu.edu/49/43/41a6ea924a449877768eb1bf9f01/equalsacrifice3-01.pdf
Two-person, finite utility at zero (continuous increasing utilities
on nonnegative incomes). The extended inverse representation is written
equivalently as equality of utility loss to the common sacrifice λ for
positive awards, and a weak upper bound on full loss for zero awards.
We prove allocation uniqueness for fixed utilities, claims and resource.
This is a consequence of the source's definition, not the full
characterization theorem from its four global behavioral axioms.
-/
namespace LeanMathProofs.Range0801_0850.N0832
structure Utility where
  u : ℝ → ℝ
  increase : StrictMonoOn u {x | 0 ≤ x}
  continuous : ContinuousOn u {x | 0 ≤ x}

structure Allocation (U V : Utility) (c d E : ℝ) where
  x : ℝ
  y : ℝ
  sacrifice : ℝ
  x0 : 0 ≤ x
  y0 : 0 ≤ y
  xBound : x ≤ c
  yBound : y ≤ d
  efficiency : x+y=E
  sacrifice0 : 0 ≤ sacrifice
  loss0 : 0 < x → U.u c - U.u x = sacrifice
  loss1 : 0 < y → V.u d - V.u y = sacrifice
  cap0 : x = 0 → U.u c - U.u 0 ≤ sacrifice
  cap1 : y = 0 → V.u d - V.u 0 ≤ sacrifice

theorem utilityOrder (U : Utility) (c x x' s s' : ℝ)
    (hx : 0 ≤ x) (hx' : 0 ≤ x')
    (h : 0 < x → U.u c-U.u x = s)
    (h' : x = 0 → U.u c-U.u 0 ≤ s)
    (h'' : 0 < x' → U.u c-U.u x' = s')
    (hs : s ≤ s') : x' ≤ x := by
  by_contra! hh
  have H := U.increase hx hx' hh
  have hxpos : 0 < x' := lt_of_le_of_lt hx hh
  have e' := h'' hxpos
  by_cases hxx : x=0
  · have e := h' hxx
    rw [hxx] at H
    linarith
  · have e := h (lt_of_le_of_ne hx (Ne.symm hxx))
    linarith

theorem uniqueness (U V : Utility) (c d E : ℝ) (A B : Allocation U V c d E) :
    A.x=B.x ∧ A.y=B.y := by
  rcases le_total A.sacrifice B.sacrifice with h|h
  · have h0 := utilityOrder U c A.x B.x A.sacrifice B.sacrifice A.x0 B.x0 A.loss0 A.cap0 B.loss0 h
    have h1 := utilityOrder V d A.y B.y A.sacrifice B.sacrifice A.y0 B.y0 A.loss1 A.cap1 B.loss1 h
    exact ⟨by linarith [A.efficiency,B.efficiency],by linarith [A.efficiency,B.efficiency]⟩
  · have h0 := utilityOrder U c B.x A.x B.sacrifice A.sacrifice B.x0 A.x0 B.loss0 B.cap0 A.loss0 h
    have h1 := utilityOrder V d B.y A.y B.sacrifice A.sacrifice B.y0 A.y0 B.loss1 B.cap1 A.loss1 h
    exact ⟨by linarith [A.efficiency,B.efficiency],by linarith [A.efficiency,B.efficiency]⟩

noncomputable def linear : Utility where
  u := id
  increase := by intro a ha b hb h; exact h
  continuous := continuous_id.continuousOn

noncomputable def model : Allocation linear linear 2 6 3 where
  x := 0
  y := 3
  sacrifice := 3
  x0 := by norm_num
  y0 := by norm_num
  xBound := by norm_num
  yBound := by norm_num
  efficiency := by norm_num
  sacrifice0 := by norm_num
  loss0 := by norm_num
  loss1 := by norm_num [linear]
  cap0 := by norm_num [linear]
  cap1 := by norm_num

theorem concrete (A : Allocation linear linear 2 6 3) : A.x=0 ∧ A.y=3 := uniqueness _ _ _ _ _ A model

#print axioms utilityOrder
#print axioms uniqueness
#print axioms model
#print axioms concrete
end LeanMathProofs.Range0801_0850.N0832

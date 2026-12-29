import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.NormNum
/-! A two-point domain specialization of the G-convex-space axioms,
Park–Kim framework with inclusion of Γ values as in
"A KKM type theorem and its applications", Bull. Austral. Math. Soc.,
https://www.cambridge.org/core/services/aop-cambridge-core/content/view/ED71D2CF39D74AD69E162E35031DDB7F/S0004972700033189a.pdf/a-kkm-type-theorem-and-its-applications.pdf#page=2
The three nonempty finite label sets are the two singletons and their
union. The 1-simplex is represented by [0,1], its faces by endpoints.
Γ singleton values are included in Γ pair. A continuous simplex map
lands in Γ pair and satisfies the face condition at the endpoints.
We derive an intermediate-value consequence for the abstract Γ pair.
-/
namespace LeanMathProofs.Range0851_0900.N0860
open Set
structure Space (X : Type*) [TopologicalSpace X] where
  d0 : X
  d1 : X
  distinct : d0 ≠ d1
  left : Set X
  right : Set X
  pair : Set X
  leftSubset : left ⊆ pair
  rightSubset : right ⊆ pair
  path : ℝ → X
  continuous : ContinuousOn path (Icc 0 1)
  face0 : path 0 ∈ left
  face1 : path 1 ∈ right
  lands : MapsTo path (Icc 0 1) pair

variable {X : Type*} [TopologicalSpace X]
theorem nonempty (G : Space X) : G.left.Nonempty ∧ G.right.Nonempty ∧ G.pair.Nonempty :=
  ⟨⟨_,G.face0⟩,⟨_,G.face1⟩,⟨_,G.leftSubset G.face0⟩⟩

theorem intermediate (G : Space X) (f : X → ℝ) (hf : Continuous f)
    (a : ℝ) (hl : ∀ x ∈ G.left, f x ≤ a) (hr : ∀ x ∈ G.right, a ≤ f x) :
    ∃ x ∈ G.pair, f x = a := by
  have h : ContinuousOn (fun t => f (G.path t)) (Icc 0 1) :=
    hf.comp_continuousOn G.continuous
  have H := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) h
    (show a ∈ Icc (f (G.path 0)) (f (G.path 1)) from ⟨hl _ G.face0,hr _ G.face1⟩)
  obtain ⟨t,ht,he⟩ := H
  exact ⟨G.path t,G.lands ht,he⟩

/-- Two-label KKM property for arbitrary closed covers of the Γ pair. -/
theorem kkmTwo (G : Space X) (U V : Set X) (hU : IsClosed U) (hV : IsClosed V)
    (hleft : G.left ⊆ U) (hright : G.right ⊆ V) (hpair : G.pair ⊆ U ∪ V) :
    (G.pair ∩ (U ∩ V)).Nonempty := by
  have hconn : IsPreconnected (G.path '' Icc 0 1) :=
    isPreconnected_Icc.image _ G.continuous
  have hcover : G.path '' Icc 0 1 ⊆ U ∪ V := by
    rintro _ ⟨t,ht,rfl⟩
    exact hpair (G.lands ht)
  have hl : (G.path '' Icc 0 1 ∩ U).Nonempty :=
    ⟨G.path 0,⟨0,by norm_num,rfl⟩,hleft G.face0⟩
  have hr : (G.path '' Icc 0 1 ∩ V).Nonempty :=
    ⟨G.path 1,⟨1,by norm_num,rfl⟩,hright G.face1⟩
  obtain ⟨x,⟨t,ht,rfl⟩,hmem⟩ := (isPreconnected_closed_iff.mp hconn) U V hU hV hcover hl hr
  exact ⟨G.path t,G.lands ht,hmem⟩

noncomputable def model : Space ℝ where
  d0 := 0
  d1 := 1
  distinct := by norm_num
  left := {0}
  right := {1}
  pair := Icc 0 1
  leftSubset := by intro x h; have e : x=0 := h; subst x; norm_num
  rightSubset := by intro x h; have e : x=1 := h; subst x; norm_num
  path := id
  continuous := continuous_id.continuousOn
  face0 := rfl
  face1 := rfl
  lands := fun _ h => h

theorem concrete : ∃ x ∈ model.pair, x=1/2 := by
  exact intermediate model id continuous_id (1/2)
    (by intro x h; have e : x=0 := h; subst x; norm_num)
    (by intro x h; have e : x=1 := h; subst x; norm_num)
#print axioms nonempty
#print axioms intermediate
#print axioms kkmTwo
#print axioms model
#print axioms concrete
end LeanMathProofs.Range0851_0900.N0860

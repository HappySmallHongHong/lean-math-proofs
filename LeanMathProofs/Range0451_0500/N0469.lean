import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
/-! Butler, Deficient topological measures on locally compact spaces,
https://arxiv.org/abs/1902.02458 . Finite-valued real nonnegative scope
on locally compact Hausdorff space, compact-additivity and inner/outer
regularity. Monotonicity on open/closed sets is derived. -/
namespace LeanMathProofs.Range0451_0500.N0469
open Set
structure DTM (X : Type) [TopologicalSpace X] where
  m : Set X→ℝ
  nonneg : ∀ s,0≤m s
  addCompact : ∀ a b,IsCompact a→IsCompact b→Disjoint a b→m (a∪b)=m a+m b
  inner : ∀ u,IsOpen u→IsLUB {v : ℝ | ∃ k : Set X,IsCompact k∧k⊆u∧m k=v} (m u)
  outer : ∀ f,IsClosed f→IsGLB {v : ℝ | ∃ u : Set X,IsOpen u∧f⊆u∧m u=v} (m f)
variable {X : Type} [TopologicalSpace X] (D : DTM X)
theorem openMono (u v : Set X) (hu : IsOpen u) (hv : IsOpen v) (h : u⊆v) : D.m u≤D.m v := by
  apply (D.inner u hu).2
  intro z hz
  obtain ⟨k,hk,hs,rfl⟩ := hz
  exact (D.inner v hv).1 ⟨k,hk,hs.trans h,rfl⟩
theorem closedMono (u v : Set X) (hu : IsClosed u) (hv : IsClosed v) (h : u⊆v) : D.m u≤D.m v := by
  apply (D.outer v hv).2
  intro z hz
  obtain ⟨k,hk,hs,rfl⟩ := hz
  exact (D.outer u hu).1 ⟨k,hk,h.trans hs,rfl⟩
noncomputable def model [TopologicalSpace X] : DTM X where
  m := fun _=>0
  nonneg := fun _=>le_rfl
  addCompact := by intros; simp
  inner := by
    intro u hu; constructor
    · rintro v ⟨k,hk,hsub,rfl⟩; exact le_rfl
    · intro v hv; exact hv ⟨∅,isCompact_empty,empty_subset _,rfl⟩
  outer := by
    intro f hf; constructor
    · rintro v ⟨k,hk,hsub,rfl⟩; exact le_rfl
    · intro v hv; exact hv ⟨univ,isOpen_univ,subset_univ _,rfl⟩
#print axioms openMono
#print axioms closedMono
#print axioms model
end LeanMathProofs.Range0451_0500.N0469

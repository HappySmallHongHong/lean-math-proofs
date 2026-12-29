import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Push

namespace LeanMathProofs.Range0601_0650.N0636
variable {α : Type*} [DecidableEq α] [Fintype α]
def WH (F : Finset (Finset α)) :=
  ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F,
    A ∩ B ∩ C = A ∩ B ∨ A ∩ B ∩ C = A ∩ C ∨ A ∩ B ∩ C = B ∩ C

structure IsClosedWeakHierarchy (F : Finset (Finset α)) : Prop where
  nonempty_ground : Nonempty α
  k0 : ∅ ∉ F
  k1 : Finset.univ ∈ F
  k2 : ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty → A ∩ B ∈ F
  wh : WH F

-- Forbidden three-point pattern characterization of (WH).
def NoTrianglePattern (F : Finset (Finset α)) :=
  ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, ¬ ∃ x y z : α,
    (x ∈ A ∧ x ∈ B ∧ x ∉ C) ∧
    (y ∈ A ∧ y ∈ C ∧ y ∉ B) ∧
    (z ∈ B ∧ z ∈ C ∧ z ∉ A)

omit [Fintype α] in
theorem wh_iff_no_triangle (F : Finset (Finset α)) : WH F ↔ NoTrianglePattern F := by
  classical
  constructor
  · rintro h A ha B hb C hc ⟨x, y, z, hx, hy, hz⟩
    rcases h A ha B hb C hc with e | e | e
    · have hm : x ∈ A ∩ B ∩ C := e.symm ▸ Finset.mem_inter.mpr ⟨hx.1, hx.2.1⟩
      exact hx.2.2 (Finset.mem_inter.mp hm).2
    · have hm : y ∈ A ∩ B ∩ C := e.symm ▸ Finset.mem_inter.mpr ⟨hy.1, hy.2.1⟩
      exact hy.2.2 (Finset.mem_inter.mp (Finset.mem_inter.mp hm).1).2
    · have hm : z ∈ A ∩ B ∩ C := e.symm ▸ Finset.mem_inter.mpr ⟨hz.1, hz.2.1⟩
      exact hz.2.2 (Finset.mem_inter.mp (Finset.mem_inter.mp hm).1).1
  · intro h A ha B hb C hc
    by_contra hn
    push_neg at hn
    apply h A ha B hb C hc
    have hex (S T : Finset α) (hs : A ∩ B ∩ C ⊆ S ∩ T)
        (hne : A ∩ B ∩ C ≠ S ∩ T) : ∃ x, x ∈ S ∩ T ∧ x ∉ A ∩ B ∩ C := by
      by_contra he
      push_neg at he
      exact hne (Finset.Subset.antisymm hs he)
    obtain ⟨x, hx, hxn⟩ := hex A B (fun _ h' => (Finset.mem_inter.mp h').1) hn.1
    obtain ⟨y, hy, hyn⟩ := hex A C (fun _ h' =>
      Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp h').1).1,
        (Finset.mem_inter.mp h').2⟩) hn.2.1
    obtain ⟨z, hz, hzn⟩ := hex B C (fun _ h' =>
      Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp h').1).2,
        (Finset.mem_inter.mp h').2⟩) hn.2.2
    refine ⟨x, y, z, ⟨(Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hx).2, ?_⟩,
      ⟨(Finset.mem_inter.mp hy).1, (Finset.mem_inter.mp hy).2, ?_⟩,
      ⟨(Finset.mem_inter.mp hz).1, (Finset.mem_inter.mp hz).2, ?_⟩⟩
    · intro hh
      exact hxn (Finset.mem_inter.mpr ⟨hx, hh⟩)
    · intro hh
      exact hyn (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy).1, hh⟩,
        (Finset.mem_inter.mp hy).2⟩)
    · intro hh
      exact hzn (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hh, (Finset.mem_inter.mp hz).1⟩,
        (Finset.mem_inter.mp hz).2⟩)

-- The triple-intersection axiom forces a triple Helly property.
theorem triple_helly {F : Finset (Finset α)} (h : IsClosedWeakHierarchy F)
    {A B C : Finset α} (ha : A ∈ F) (hb : B ∈ F) (hc : C ∈ F)
    (hab : (A ∩ B).Nonempty) (hac : (A ∩ C).Nonempty) (hbc : (B ∩ C).Nonempty) :
    (A ∩ B ∩ C).Nonempty := by
  rcases h.wh A ha B hb C hc with e | e | e
  · rwa [e]
  · rwa [e]
  · rwa [e]

-- Hence the nonempty triple intersection is itself a cluster.
theorem triple_cluster {F : Finset (Finset α)} (h : IsClosedWeakHierarchy F)
    {A B C : Finset α} (ha : A ∈ F) (hb : B ∈ F) (hc : C ∈ F)
    (hab : (A ∩ B).Nonempty) (hac : (A ∩ C).Nonempty) (hbc : (B ∩ C).Nonempty) :
    A ∩ B ∩ C ∈ F :=
  h.k2 (A ∩ B) (h.k2 A ha B hb hab) C hc (triple_helly h ha hb hc hab hac hbc)

def family : Finset (Finset (Fin 3)) :=
  {{0}, {1}, {2}, {0, 1}, {1, 2}, {0, 1, 2}}

theorem family_model : IsClosedWeakHierarchy family where
  nonempty_ground := ⟨0⟩
  k0 := by unfold family; decide
  k1 := by unfold family; decide
  k2 := by unfold family; decide
  wh := by unfold WH family; decide

-- It is grounded but not an ordinary hierarchy: two overlapping incomparable clusters.
theorem model_not_hierarchy :
    ({0, 1} : Finset (Fin 3)) ∈ family ∧
    ({1, 2} : Finset (Fin 3)) ∈ family ∧
    ¬ ({0, 1} : Finset (Fin 3)) ⊆ {1, 2} ∧
    ¬ ({1, 2} : Finset (Fin 3)) ⊆ {0, 1} ∧
    (({0, 1} : Finset (Fin 3)) ∩ {1, 2}).Nonempty := by
  unfold family
  decide

#print axioms wh_iff_no_triangle
#print axioms triple_helly
#print axioms triple_cluster
#print axioms family_model
#print axioms model_not_hierarchy
end LeanMathProofs.Range0601_0650.N0636

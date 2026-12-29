import Mathlib.Order.Filter.Map
/-! Keller Cauchy spaces: a family of proper Cauchy filters, containing
all point filters, stable under proper refinement and intersection of
meshing Cauchy filters. See https://msp.org/pjm/1974/51-2/pjm-v51-n2-p18-s.pdf .
Use Lean's reverse filter order: meet = common refinement,
join = intersection of the sets of filter members.
-/
namespace LeanMathProofs.Range0301_0350.N0347
open Filter
structure CS (X : Type) where
  nonempty : Nonempty X
  C : Filter X → Prop
  proper : ∀ F, C F → F.NeBot
  point : ∀ x, C (pure x)
  refineF : ∀ F G, C F → G≤F → G.NeBot → C G
  mesh : ∀ F G, C F → C G → (F⊓G).NeBot → C (F⊔G)

variable {X : Type} (C : CS X)
def equiv (F G : Filter X) := C.C (F⊔G)

theorem transitive (F G H : Filter X) (hFG : equiv C F G) (hGH : equiv C G H)
    (hF : C.C F) (hG : C.C G) : equiv C F H := by
  have hm : ((F⊔G)⊓(G⊔H)).NeBot :=
    (C.proper G hG).mono (le_inf le_sup_right le_sup_left)
  have hall := C.mesh (F⊔G) (G⊔H) hFG hGH hm
  have hle : F⊔H ≤ (F⊔G)⊔(G⊔H) :=
    sup_le (le_trans le_sup_left le_sup_left) (le_trans le_sup_right le_sup_right)
  exact C.refineF _ _ hall hle ((C.proper F hF).mono le_sup_left)

def model : CS Bool where
  nonempty := ⟨false⟩
  C := fun F => F.NeBot
  proper := fun _ h => h
  point := fun _ => inferInstance
  refineF := fun _ _ _ _ h => h
  mesh := fun _ _ hF _ _ => hF.mono le_sup_left

#print axioms transitive
#print axioms model
end LeanMathProofs.Range0301_0350.N0347

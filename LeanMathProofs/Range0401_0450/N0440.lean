import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff
/-! Spanier quasi-topology, compact Hausdorff probes, Xu's exposition
https://cj-xu.github.io/talks/xu-4wft.pdf#page=9 .
All compact Hausdorff test spaces in one universe, with finite jointly
surjective continuous families. Product construction and universal property. -/
namespace LeanMathProofs.Range0401_0450.N0440
structure CH where
  carrier : Type
  top : TopologicalSpace carrier
  compact : @CompactSpace carrier top
  hausdorff : @T2Space carrier top
attribute [instance] CH.top CH.compact CH.hausdorff
structure QT (X : Type) where
  P : (K : CH)→(K.carrier→X)→Prop
  constant : ∀ K x, P K (fun _=>x)
  pull : ∀ K L (f : K.carrier→X) (g : L.carrier→K.carrier), P K f → Continuous g → P L (f∘g)
  glue : ∀ K (n : Nat) (L : Fin n→CH)
    (g : (i : Fin n)→(L i).carrier→K.carrier),
    (∀ i, Continuous (g i)) → (∀ x, ∃ i y, g i y=x) →
    ∀ f, (∀ i, P (L i) (f∘g i)) → P K f
def product {X Y : Type} (A : QT X) (B : QT Y) : QT (X×Y) where
  P := fun K f=>A.P K (Prod.fst∘f) ∧ B.P K (Prod.snd∘f)
  constant := fun K x => ⟨A.constant K x.1,B.constant K x.2⟩
  pull := fun K L f g h hg => ⟨A.pull K L _ g h.1 hg,B.pull K L _ g h.2 hg⟩
  glue := by
    intro K n L g hc hs f hf
    exact ⟨A.glue K n L g hc hs _ (fun i=>(hf i).1), B.glue K n L g hc hs _ (fun i=>(hf i).2)⟩
def QCont {X Y : Type} (A : QT X) (B : QT Y) (f : X→Y) :=
  ∀ K p, A.P K p→B.P K (f∘p)
theorem productUniversal {W X Y : Type} (C : QT W) (A : QT X) (B : QT Y) (f : W→X×Y) :
    QCont C (product A B) f ↔ QCont C A (Prod.fst∘f) ∧ QCont C B (Prod.snd∘f) := by
  constructor
  · intro h
    exact ⟨fun K p hp=>(h K p hp).1,fun K p hp=>(h K p hp).2⟩
  · rintro ⟨h,k⟩ K p hp
    exact ⟨h K p hp,k K p hp⟩
def model : QT Bool where
  P := fun _ _=>True
  constant := fun _ _=>trivial
  pull := fun _ _ _ _ _ _=>trivial
  glue := fun _ _ _ _ _ _ _ _=>trivial
#print axioms product
#print axioms productUniversal
#print axioms model
end LeanMathProofs.Range0401_0450.N0440

import Mathlib.Data.Set.Lattice
/-! Brown and Ertürk texture/ditopology, as stated in
A Note on Ditopological Texture Spaces, Topology Proceedings 33 (2009)
211–223, §2: https://topology.nipissingu.ca/tp/reprints/v33/tp33015.pdf#page=3 .
Texturing is a point-separating completely distributive lattice of subsets,
with set intersections for meets and finite unions for finite joins.
Arbitrary join is described by the intersection of all texture upper bounds.
A ditopology independently specifies open and closed texture subfamilies.
-/
namespace LeanMathProofs.Range0601_0650.N0649
def join {X : Type} (T : Set (Set X)) (A : Set (Set X)) : Set X :=
  {x | ∀ U ∈ T, (∀ V ∈ A, V ⊆ U) → x ∈ U}

structure Texture (X : Type) where
  T : Set (Set X)
  empty : ∅ ∈ T
  full : Set.univ ∈ T
  separate : ∀ x y : X, x ≠ y → ∃ U ∈ T, (x ∈ U ∧ y ∉ U) ∨ (y ∈ U ∧ x ∉ U)
  meet : ∀ A : Set (Set X), A ⊆ T → ⋂₀ A ∈ T
  union : ∀ U ∈ T, ∀ V ∈ T, U ∪ V ∈ T
  dist : ∀ (I : Type) (J : I → Type) (A : ∀ i, J i → Set X),
    (∀ i j, A i j ∈ T) →
    (⋂ i, join T (Set.range (A i))) = join T (Set.range (fun f : ∀ i, J i => ⋂ i, A i (f i)))

structure Ditopology (X : Type) extends Texture X where
  opens : Set (Set X)
  closed : Set (Set X)
  openSub : opens ⊆ T
  closedSub : closed ⊆ T
  openEmpty : ∅ ∈ opens
  openFull : Set.univ ∈ opens
  closedEmpty : ∅ ∈ closed
  closedFull : Set.univ ∈ closed
  openMeet : ∀ U ∈ opens, ∀ V ∈ opens, U ∩ V ∈ opens
  openJoin : ∀ A : Set (Set X), A ⊆ opens → join T A ∈ opens
  closedUnion : ∀ U ∈ closed, ∀ V ∈ closed, U ∪ V ∈ closed
  closedMeet : ∀ A : Set (Set X), A ⊆ closed → ⋂₀ A ∈ closed

def pset {X : Type} (T : Texture X) (x : X) : Set X :=
  ⋂₀ {U ∈ T.T | x ∈ U}

theorem pMember {X : Type} (T : Texture X) (x : X) : x ∈ pset T x := by
  exact Set.mem_sInter.mpr (fun U hU => hU.2)

theorem pTexture {X : Type} (T : Texture X) (x : X) : pset T x ∈ T.T :=
  T.meet _ (fun _ h => h.1)

theorem pInjective {X : Type} (T : Texture X) : Function.Injective (pset T) := by
  intro x y h
  by_contra hn
  obtain ⟨U,hU,hsep⟩ := T.separate x y hn
  rcases hsep with hsep|hsep
  · have hp := pMember T y
    rw [← h] at hp
    exact hsep.2 (Set.mem_sInter.mp hp U ⟨hU,hsep.1⟩)
  · have hp := pMember T x
    rw [h] at hp
    exact hsep.2 (Set.mem_sInter.mp hp U ⟨hU,hsep.1⟩)

theorem pRepresentation {X : Type} (T : Texture X) (U : Set X) (hU : U ∈ T.T) :
    (⋃ x ∈ U, pset T x) = U := by
  ext z
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨x,hx,hz⟩
    exact Set.mem_sInter.mp hz U ⟨hU,hx⟩
  · intro hz
    exact ⟨z,hz,pMember T z⟩

theorem fullJoin {X : Type} (A : Set (Set X)) :
    join (Set.univ : Set (Set X)) A = ⋃₀ A := by
  ext x
  constructor
  · intro hx
    exact hx (⋃₀ A) (Set.mem_univ _) (fun _ h => Set.subset_sUnion_of_mem h)
  · intro hx U _ hU
    obtain ⟨V,hV,hxV⟩ := Set.mem_sUnion.mp hx
    exact hU V hV hxV

noncomputable def discrete (X : Type) : Ditopology X where
  T := Set.univ
  empty := Set.mem_univ _
  full := Set.mem_univ _
  separate := by
    intro x y h
    exact ⟨{x},Set.mem_univ _,Or.inl ⟨rfl,fun hy => h hy.symm⟩⟩
  meet := by intros; exact Set.mem_univ _
  union := by intros; exact Set.mem_univ _
  dist := by
    classical
    intro I J A _
    simp only [fullJoin]
    ext x
    simp only [Set.mem_iInter, Set.mem_sUnion, Set.mem_range, exists_exists_eq_and]
    constructor
    · intro h
      choose f hf using h
      exact ⟨f,hf⟩
    · rintro ⟨f,hf⟩ i
      exact ⟨f i,hf i⟩
  opens := Set.univ
  closed := Set.univ
  openSub := Set.Subset.rfl
  closedSub := Set.Subset.rfl
  openEmpty := Set.mem_univ _
  openFull := Set.mem_univ _
  closedEmpty := Set.mem_univ _
  closedFull := Set.mem_univ _
  openMeet := by intros; exact Set.mem_univ _
  openJoin := by intros; exact Set.mem_univ _
  closedUnion := by intros; exact Set.mem_univ _
  closedMeet := by intros; exact Set.mem_univ _

theorem concrete : pset (discrete Bool).toTexture true ≠ pset (discrete Bool).toTexture false :=
  fun h => Bool.noConfusion (pInjective _ h)
#print axioms pInjective
#print axioms pRepresentation
#print axioms discrete
#print axioms concrete
end LeanMathProofs.Range0601_0650.N0649

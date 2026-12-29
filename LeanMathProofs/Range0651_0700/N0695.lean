import Mathlib.Data.Set.Lattice
/-! Cantone–Giarlotta–Watson, Choice resolutions, Social Choice and Welfare
56 (2021)713–753, §2 one-point resolution and Theorem 2 alpha preservation.
https://www.iris.unict.it/retrieve/dfe4d22e-2829-bb0a-e053-d805fe0a78d9/Cantone2020_Article_ChoiceResolutions.pdf
Base ground set Option X, distinguished point none, replaced by a disjoint
fiber Y. Menus are arbitrary sets; empty menu is assigned empty choice.
-/
namespace LeanMathProofs.Range0651_0700.N0695
structure Choice (X : Type*) where
  c : Set X → Set X
  contractive : ∀ A, c A ⊆ A
  nonempty : ∀ A, A.Nonempty → (c A).Nonempty

def alpha {X : Type*} (C : Choice X) : Prop :=
  ∀ A B : Set X, A ⊆ B → ∀ x ∈ A, x ∈ C.c B → x ∈ C.c A

def project {X Y : Type*} : Sum X Y → Option X
  | .inl x => some x
  | .inr _ => none

def fibers {X Y : Type*} (s : Set (Sum X Y)) : Set Y := Sum.inr ⁻¹' s

def resolved {X Y : Type*} (C : Choice (Option X)) (D : Choice Y)
    (s : Set (Sum X Y)) : Set (Sum X Y) :=
  {u | u ∈ s ∧ project u ∈ C.c (project '' s) ∧
    match u with
    | .inl _ => True
    | .inr y => y ∈ D.c (fibers s)}

def resolution {X Y : Type*} (C : Choice (Option X)) (D : Choice Y) :
    Choice (Sum X Y) where
  c := resolved C D
  contractive := fun _ _ h => h.1
  nonempty := by
    intro s hs
    obtain ⟨a,ha⟩ := C.nonempty (project '' s) (hs.image project)
    obtain ⟨u,hu,hp⟩ := C.contractive _ ha
    cases u with
    | inl x =>
      refine ⟨Sum.inl x,hu,?_ , trivial⟩
      rwa [hp]
    | inr y =>
      have hn : (fibers s).Nonempty := ⟨y,hu⟩
      obtain ⟨z,hz⟩ := D.nonempty _ hn
      refine ⟨Sum.inr z,D.contractive _ hz,?_ ,hz⟩
      change none ∈ C.c (project '' s)
      change none = a at hp
      exact hp.symm ▸ ha

theorem preservesAlpha {X Y : Type*} (C : Choice (Option X)) (D : Choice Y)
    (hc : alpha C) (hd : alpha D) : alpha (resolution C D) := by
  intro A B h u hu hB
  refine ⟨hu,hc _ _ (Set.image_mono h) _ (Set.mem_image_of_mem _ hu) hB.2.1,?_⟩
  cases u with
  | inl x => trivial
  | inr y =>
    exact hd _ _ (Set.preimage_mono h) y hu hB.2.2

def identity (X : Type*) : Choice X where
  c := id
  contractive := fun _ => Set.Subset.rfl
  nonempty := fun _ h => h

theorem identityAlpha (X : Type*) : alpha (identity X) := by
  intro A B h x hx _
  exact hx

noncomputable def favorFiber (X : Type*) : Choice (Option X) := by
  classical
  refine { c := fun s => if none ∈ s then {none} else s, contractive := ?_, nonempty := ?_ }
  · intro s a ha
    split at ha
    · have e : a = none := ha
      simpa [e]
    · exact ha
  · intro s hs
    split
    · exact ⟨none,rfl⟩
    · exact hs

theorem favorAlpha (X : Type*) : alpha (favorFiber X) := by
  classical
  intro A B h x hx hb
  unfold favorFiber at hb ⊢
  dsimp at hb ⊢
  by_cases hn : none ∈ B
  · simp [hn] at hb
    subst x
    simp [hx]
  · have ha : none ∉ A := fun ha => hn (h ha)
    simp [ha,hx]

noncomputable def model : Choice (Sum Unit Bool) := resolution (favorFiber Unit) (identity Bool)

theorem concrete : Sum.inr true ∈ model.c Set.univ ∧ Sum.inl () ∉ model.c Set.univ := by
  classical
  have h : (none : Option Unit) ∈ project '' (Set.univ : Set (Sum Unit Bool)) :=
    ⟨Sum.inr true,Set.mem_univ _,rfl⟩
  simp [model,resolution,resolved,favorFiber,h,project,identity,fibers]
#print axioms resolution
#print axioms preservesAlpha
#print axioms model
#print axioms concrete
end LeanMathProofs.Range0651_0700.N0695

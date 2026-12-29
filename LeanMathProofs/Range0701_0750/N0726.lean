import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
/-! "Individually acceptable choice correspondences", §3, Median and WrARP
axioms, Theorem 1: https://www.bgu.ac.il/media/doebvcy5/2015.pdf#page=4
Choice chooses the upper half (rounded up) of each finite menu. We derive
transitivity of the strict pairwise revealed relation, using the median
size on a three-item menu; no global preference relation is assumed.
-/
namespace LeanMathProofs.Range0701_0750.N0726
structure IACC (X : Type*) [DecidableEq X] where
  c : Finset X → Finset X
  subset : ∀ s, c s ⊆ s
  median : ∀ s, (c s).card = (s.card+1)/2
  wrarp : ∀ A B x y, x ∈ A → y ∈ A → x ∈ B → y ∈ B →
    x ∈ c A → y ∉ c A → ¬ (y ∈ c B ∧ x ∉ c B)

variable {X : Type*} [DecidableEq X]
def beats (C : IACC X) (x y : X) : Prop :=
  x ≠ y ∧ x ∈ C.c {x,y}

theorem pairExclusive (C : IACC X) (x y : X) (h : beats C x y) :
    y ∉ C.c {x,y} := by
  intro hy
  have hc := C.median {x,y}
  have hxy : x ∉ ({y} : Finset X) := by simpa using h.1
  rw [Finset.card_insert_of_not_mem hxy] at hc
  simp at hc
  have hs : ({x,y} : Finset X) ⊆ C.c {x,y} := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact h.2
    · exact hy
  have hcard := Finset.card_le_card hs
  simp [Finset.card_insert_of_not_mem hxy,hc] at hcard

theorem upward (C : IACC X) (x y : X) (h : beats C x y)
    (A : Finset X) (hx : x ∈ A) (hy : y ∈ A) (hys : y ∈ C.c A) : x ∈ C.c A := by
  by_contra hn
  exact C.wrarp {x,y} A x y (by simp) (by simp) hx hy h.2
    (pairExclusive C x y h) ⟨hys,hn⟩

theorem pairTotal (C : IACC X) (x y : X) (h : x ≠ y) : beats C x y ∨ beats C y x := by
  have hc := C.median {x,y}
  have hxy : x ∉ ({y} : Finset X) := by simpa using h
  rw [Finset.card_insert_of_not_mem hxy] at hc
  simp at hc
  have hn := Finset.card_pos.mp (show 0 < (C.c {x,y}).card by omega)
  obtain ⟨z,hz⟩ := hn
  have hz' := C.subset _ hz
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz'
  rcases hz' with rfl|rfl
  · exact Or.inl ⟨h,hz⟩
  · right
    refine ⟨Ne.symm h,?_⟩
    simpa [Finset.pair_comm] using hz

theorem transitive (C : IACC X) (x y z : X) (hxy : beats C x y)
    (hyz : beats C y z) : beats C x z := by
  have hxz : x ≠ z := by
    intro he
    subst z
    exact pairExclusive C x y hxy (by simpa [Finset.pair_comm] using hyz.2)
  rcases pairTotal C x z hxz with h|hzx
  · exact h
  · let A : Finset X := {x,y,z}
    have hmemx : x ∈ A := by simp [A]
    have hmemy : y ∈ A := by simp [A]
    have hmemz : z ∈ A := by simp [A]
    have hcA : A.card = 3 := by
      simp [A,Finset.card_insert_of_not_mem, hxy.1,hyz.1,hxz]
    have hc := C.median A
    rw [hcA] at hc
    have hn := Finset.card_pos.mp (show 0 < (C.c A).card by omega)
    obtain ⟨a,ha⟩ := hn
    have ha' := C.subset A ha
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at ha'
    have hAll : x ∈ C.c A ∧ y ∈ C.c A ∧ z ∈ C.c A := by
      rcases ha' with rfl|rfl|rfl
      · have hz := upward C z a hzx _ hmemz hmemx ha
        exact ⟨ha,upward C y z hyz _ hmemy hmemz hz,hz⟩
      · have hx := upward C x a hxy _ hmemx hmemy ha
        exact ⟨hx,ha,upward C z x hzx _ hmemz hmemx hx⟩
      · have hy := upward C y a hyz _ hmemy hmemz ha
        exact ⟨upward C x y hxy _ hmemx hmemy hy,hy,ha⟩
    have hs : A ⊆ C.c A := by
      intro a ha
      simp only [A,Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl|rfl|rfl
      · exact hAll.1
      · exact hAll.2.1
      · exact hAll.2.2
    have hcard := Finset.card_le_card hs
    omega

def choose (s : Finset (Fin 3)) : Finset (Fin 3) :=
  s.filter (fun x => (s.filter (fun y => x < y)).card < (s.card+1)/2)

def model : IACC (Fin 3) where
  c := choose
  subset := by decide
  median := by decide
  wrarp := by decide

theorem concrete : model.c Finset.univ = {1,2} ∧ model.c {0,1} = {1} := by decide
#print axioms pairExclusive
#print axioms transitive
#print axioms model
#print axioms concrete
end LeanMathProofs.Range0701_0750.N0726

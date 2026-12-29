import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic
/-! Foulis–Randall test spaces; Harding–Wilce, A Primer on Probabilistic
Models, Def1,4,5 (finite outcome/tests scope),
https://math.nmsu.edu/people/personal-pages/files/TES_2026.pdf#page=5 .
Complementarity uses union forming a TEST (not merely an event).
Algebraicity requires common-complement events have same complements;
derive transitivity of perspectivity. -/
namespace LeanMathProofs.Range0501_0550.N0504
structure TS (X : Type) [DecidableEq X] where
  test : Finset X→Prop
  inhabited : Nonempty X
  nonempty : ∀ t,test t→t.Nonempty
  covering : ∀ x,∃ t,test t∧x∈t
  antichain : ∀ s t,test s→test t→s⊆t→s=t
variable {X : Type} [DecidableEq X] (T : TS X)
def event (a : Finset X) := ∃ t,T.test t∧a⊆t
def complement (a b : Finset X) := Disjoint a b∧T.test (a∪b)
def perspective (a b : Finset X) := ∃ c,complement T a c∧complement T b c
def algebraic := ∀ a b,perspective T a b→∀ c,complement T a c↔complement T b c
theorem perspectiveRefl (a : Finset X) (h : event T a) : perspective T a a := by
  obtain ⟨t,ht,hs⟩:=h
  have hu : a∪(t\a)=t := Finset.union_sdiff_of_subset hs
  have hc : complement T a (t\a) := ⟨Finset.disjoint_sdiff,by rw [hu]; exact ht⟩
  exact ⟨t\a,hc,hc⟩
theorem perspectiveTrans (h : algebraic T) (a b c : Finset X)
    (hab : perspective T a b) (hbc : perspective T b c) : perspective T a c := by
  obtain ⟨d,hd,he⟩:=hbc
  exact ⟨d,(h a b hab d).mpr hd,he⟩
def model : TS Bool where
  test := fun t=>t=Finset.univ
  inhabited:=⟨true⟩
  nonempty:=by intro t h; subst t; exact ⟨true,by simp⟩
  covering:=fun x=>⟨Finset.univ,rfl,Finset.mem_univ x⟩
  antichain:=by intro s t hs ht _; exact hs.trans ht.symm
-- literal manuscript typo leads to indiscriminate perspective.
def literalComplement (a b : Finset X) := Disjoint a b∧event T (a∪b)
theorem literalPerspectiveAll (a b : Finset X) (ha : event T a) (hb : event T b) :
    ∃ c,literalComplement T a c∧literalComplement T b c := by
  refine ⟨∅,⟨Finset.disjoint_empty_right _,?_⟩,⟨Finset.disjoint_empty_right _,?_⟩⟩ <;> simpa
theorem correctedNotAll : ¬perspective model (∅ : Finset Bool) {true} := by
  rintro ⟨c,h,k⟩
  have hc : c=Finset.univ := by simpa [model,complement] using h.2
  have hh := k.1
  rw [hc] at hh
  exact (Finset.disjoint_left.mp hh (Finset.mem_singleton_self true) (Finset.mem_univ true))
#print axioms perspectiveRefl
#print axioms perspectiveTrans
#print axioms model
#print axioms literalPerspectiveAll
#print axioms correctedNotAll
end LeanMathProofs.Range0501_0550.N0504

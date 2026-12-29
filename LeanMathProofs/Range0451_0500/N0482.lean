import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! Wygralak, scalar cardinality of finite fuzzy sets P1–P3,
https://irafm.osu.cz/f/Conferences/FSTA_2018Sli.pdf#page=41 .
Arbitrary finite universe; derive singleton location invariance and full
sum representation by decomposition into disjoint supported singletons. -/
namespace LeanMathProofs.Range0451_0500.N0482
open scoped BigOperators
abbrev F (X : Type) := {f : X→ℝ // ∀ x, 0≤f x∧f x≤1}
def emptyF (X : Type) : F X := ⟨fun _=>0,fun _=>⟨le_rfl,zero_le_one⟩⟩
def oneAt {X : Type} [DecidableEq X] (x : X) (a : ℝ) (h : 0≤a∧a≤1) : F X :=
  ⟨fun y=>if y=x then a else 0,by intro y; dsimp; split; exact h; exact ⟨le_rfl,zero_le_one⟩⟩
noncomputable def join {X : Type} (a b : F X) : F X :=
  ⟨fun x=>max (a.val x) (b.val x),fun x=>⟨(a.property x).1.trans (le_max_left _ _),max_le (a.property x).2 (b.property x).2⟩⟩
structure Card (X : Type) [DecidableEq X] [Fintype X] where
  C : F X→ℝ
  nonneg : ∀ f,0≤C f
  normalize : ∀ x,C (oneAt x 1 ⟨zero_le_one,le_rfl⟩)=1
  mono : ∀ x y a b ha hb,a≤b→C (oneAt x a ha)≤C (oneAt y b hb)
  add : ∀ a b, (∀ x,min (a.val x) (b.val x)=0)→C (join a b)=C a+C b
variable {X : Type} [DecidableEq X] [Fintype X] (C : Card X)
theorem locationInvariant (x y : X) (a : ℝ) (h : 0≤a∧a≤1) :
    C.C (oneAt x a h)=C.C (oneAt y a h) :=
  le_antisymm (C.mono x y a a h h le_rfl) (C.mono y x a a h h le_rfl)
theorem emptyZero : C.C (emptyF X)=0 := by
  have h := C.add (emptyF X) (emptyF X) (by intro x; simp [emptyF])
  have e : join (emptyF X) (emptyF X)=emptyF X := by apply Subtype.ext; funext x; simp [join,emptyF]
  rw [e] at h
  linarith
def restrict (a : F X) (s : Finset X) : F X :=
  ⟨fun x=>if x∈s then a.val x else 0,by intro x; dsimp; split; exact a.property x; exact ⟨le_rfl,zero_le_one⟩⟩
theorem representationOn (a : F X) (s : Finset X) :
    C.C (restrict a s)=∑ x ∈ s,C.C (oneAt x (a.val x) (a.property x)) := by
  induction s using Finset.induction_on with
  | empty =>
    have e : restrict a ∅=emptyF X := by apply Subtype.ext; funext x; simp [restrict,emptyF]
    rw [e,emptyZero]; simp
  | insert x s hx ih =>
    have dis : ∀ y,min ((oneAt x (a.val x) (a.property x)).val y) ((restrict a s).val y)=0 := by
      intro y; by_cases h : y=x
      · subst y; simp [oneAt,restrict,hx,min_eq_right (a.property x).1]
      · simp only [oneAt,restrict,h,ite_false]
        apply min_eq_left
        split
        · exact (a.property y).1
        · exact le_rfl
    have e : restrict a (insert x s)=join (oneAt x (a.val x) (a.property x)) (restrict a s) := by
      apply Subtype.ext; funext y
      by_cases hy : y=x
      · subst y; simp [restrict,join,oneAt,hx,max_eq_left (a.property x).1]
      · by_cases hs : y∈s
        · simp [restrict,join,oneAt,hy,hs,max_eq_right (a.property y).1]
        · simp [restrict,join,oneAt,hy,hs]
    rw [e,C.add _ _ dis,ih,Finset.sum_insert hx]
theorem representation (a : F X) :
    C.C a=∑ x : X,C.C (oneAt x (a.val x) (a.property x)) := by
  have e : restrict a Finset.univ=a := by apply Subtype.ext; funext x; simp [restrict]
  calc
    C.C a = C.C (restrict a Finset.univ) := congrArg C.C e.symm
    _ = _ := representationOn C a Finset.univ
noncomputable def model : Card Bool where
  C := fun f=> f.val true+f.val false
  nonneg := fun f=>add_nonneg (f.property true).1 (f.property false).1
  normalize := by intro x; cases x <;> simp [oneAt]
  mono := by intro x y a b ha hb h; cases x <;> cases y <;> simpa [oneAt] using h
  add := by
    intro a b h
    change max (a.val true) (b.val true)+max (a.val false) (b.val false)=
      a.val true+a.val false+(b.val true+b.val false)
    have e (x : Bool) : max (a.val x) (b.val x)=a.val x+b.val x := by
      have hh:=h x
      by_cases hle : a.val x≤b.val x
      · rw [min_eq_left hle] at hh; rw [max_eq_right hle,hh,zero_add]
      · have hle' := le_of_not_ge hle
        rw [min_eq_right hle'] at hh; rw [max_eq_left hle',hh,add_zero]
    rw [e,e]; ring
#print axioms representation
#print axioms locationInvariant
#print axioms model
end LeanMathProofs.Range0451_0500.N0482

import Mathlib
namespace LeanMathProofs.Range1701_1750.N1743
/- Gadouleau, JCMCC131 (2026), Proposition3.2 proof. Trapspace intersection and closure comparison, with cubical space predicates from actual Boolean coordinates. -/
abbrev B (n:ℕ) := Fin n→Bool
def between {n:ℕ} (a b z:B n) : Prop := ∀ i, z i=a i ∨ z i=b i
def cube {n:ℕ} (S:Set (B n)) : Prop := ∀ a∈S,∀ b∈S,∀ z,between a b z→z∈S
def trap {n:ℕ} (f:B n→B n) (S:Set (B n)) : Prop :=
  cube S ∧ ∀ x∈S,f x∈S
def hull {n:ℕ} (f:B n→B n) (x:B n) : Set (B n) :=
  {z | ∀ S, trap f S → x∈S → z∈S}
theorem root_mem {n:ℕ} (f:B n→B n) (x:B n) : x∈hull f x := by
  intro S h hs; exact hs
theorem hull_trap {n:ℕ} (f:B n→B n) (x:B n) : trap f (hull f x) := by
  constructor
  · intro a ha b hb z hz S hS hx
    exact hS.1 a (ha S hS hx) b (hb S hS hx) z hz
  · intro z hz S hS hx
    exact hS.2 z (hz S hS hx)
theorem hull_nested {n:ℕ} (f:B n→B n) {x y:B n} (hy:y∈hull f x) :
    hull f y⊆hull f x := by
  intro z hz
  exact hz (hull f x) (hull_trap f x) hy
theorem hull_compare {n:ℕ} (f g:B n→B n)
    (hfg:∀ x,between x (g x) (f x)) (x:B n) : hull f x⊆hull g x := by
  intro z hz S hs hx
  apply hz S _ hx
  exact ⟨hs.1,fun a ha=>hs.1 a ha (g a) (hs.2 a ha) (f a) (hfg a)⟩
theorem closure_same {n:ℕ} (f g:B n→B n)
    (hfg:∀ x,between x (g x) (f x)) (hg:∀ x,g x∈hull f x) (x:B n) :
    hull g x=hull f x := by
  apply Set.Subset.antisymm
  · intro z hz
    apply hz (hull f x) _ (root_mem f x)
    exact ⟨(hull_trap f x).1,fun a ha=>hull_nested f ha (hg a)⟩
  · exact hull_compare f g hfg x
theorem one_flip_full : (fun _ : Fin 1=>true) ∈
    hull (fun x : B 1=>fun i=> !x i) (fun _=>false) := by
  intro S hS hx
  simpa using hS.2 (fun _=>false) hx
#print axioms root_mem
#print axioms hull_trap
#print axioms hull_nested
#print axioms hull_compare
#print axioms closure_same
#print axioms one_flip_full
end LeanMathProofs.Range1701_1750.N1743

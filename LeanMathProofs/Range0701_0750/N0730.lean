import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Lattice
/-! Woeginger, An axiomatic characterization of the Hirsch-index,
Mathematical Social Sciences 56(2)224–232 (2008), Def.2.1 and Thm4.3
(the maximum-index characterization, A1,A2,C).
https://sci2s.ugr.es/sites/default/files/files/TematicWebSites/hindex/Woeginger2008.pdf#page=4
Citation lists are unsorted with permutation invariance; inserting arbitrary
citations and increasing coordinates express the source dominance order.
A1 and A2 use the equivalent monotone threshold versions.
-/
namespace LeanMathProofs.Range0701_0750.N0730
def highest : List ℕ → ℕ
  | [] => 0
  | a::l => max a (highest l)

structure Index where
  f : List ℕ → ℕ
  zero : ∀ l, (∀ a ∈ l, a = 0) → f l = 0
  perm : ∀ l m, l.Perm m → f l = f m
  monoInsert : ∀ a l, f l ≤ f (a::l)
  monoCoord : ∀ l m, List.Forall₂ (· ≤ ·) l m → f l ≤ f m
  A1 : ∀ a l, a ≤ f l → f (a::l) = f l
  A2 : ∀ a l, f l < a → f l < f (a::l)
  C : ∀ l m, List.Forall₂ (fun x y => x ≤ y ∧ y ≤ x+1) l m →
    f m ≤ f l+1

theorem highestBound (l : List ℕ) (a : ℕ) : highest l ≤ a ↔ ∀ x ∈ l, x ≤ a := by
  induction l with
  | nil => simp [highest]
  | cons x t ih => simp [highest,max_le_iff,ih]

theorem highestMem (l : List ℕ) (x : ℕ) (hx : x ∈ l) : x ≤ highest l :=
  (highestBound l _).mp le_rfl _ hx

theorem predForall (l : List ℕ) :
    List.Forall₂ (fun x y : ℕ => x ≤ y ∧ y ≤ x+1) (l.map (fun x => x-1)) l := by
  induction l with
  | nil => exact List.Forall₂.nil
  | cons a t ih =>
    apply List.Forall₂.cons
    · dsimp
      omega
    · exact ih

theorem upperBound (I : Index) (k : ℕ) (l : List ℕ) (he : highest l ≤ k) : I.f l ≤ k := by
  induction k generalizing l with
  | zero =>
    have hz : ∀ x ∈ l, x = 0 := by
      intro x hx
      have h := highestMem l x hx
      omega
    rw [I.zero l hz]
  | succ k ih =>
    let m := l.map (fun x => x-1)
    have hm : highest m ≤ k := by
      apply (highestBound _ _).mpr
      intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      have hh := highestMem l y hy
      omega
    have hu := ih m hm
    have hc := I.C m l (predForall l)
    omega

theorem upper (I : Index) (l : List ℕ) : I.f l ≤ highest l :=
  upperBound I _ l le_rfl

def stairs : ℕ → List ℕ | 0 => [] | n+1 => (n+1)::stairs n

theorem highestStairs (k : ℕ) : highest (stairs k) = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [stairs,highest,ih]

theorem stairsValue (I : Index) (k : ℕ) : I.f (stairs k) = k := by
  induction k with
  | zero => exact I.zero [] (by simp)
  | succ k ih =>
    have he := I.A2 (k+1) (stairs k) (by omega)
    have hu := upper I (stairs (k+1))
    rw [highestStairs] at hu
    change I.f (stairs k) < I.f (stairs (k+1)) at he
    omega

def model : Index where
  f := highest
  zero := by
    intro l h
    exact Nat.eq_zero_of_le_zero ((highestBound _ _).mpr (fun x hx => by rw [h x hx]))
  perm := by
    intro l m h
    apply le_antisymm
    · exact (highestBound _ _).mpr (fun x hx => highestMem m x (h.mem_iff.mp hx))
    · exact (highestBound _ _).mpr (fun x hx => highestMem l x (h.mem_iff.mpr hx))
  monoInsert := fun a l => le_max_right _ _
  monoCoord := by
    intro l m h
    induction h with
    | nil => exact le_rfl
    | cons hab htl ih => exact max_le_max hab ih
  A1 := fun a l h => max_eq_right h
  A2 := by
    intro a l h
    change highest l < max a (highest l)
    exact lt_of_lt_of_le h (le_max_left _ _)
  C := by
    intro l m h
    induction h with
    | nil => decide
    | @cons a b l m hab htl ih =>
      change max b (highest m) ≤ max a (highest l)+1
      have h1 := le_max_left a (highest l)
      have h2 := le_max_right a (highest l)
      exact max_le (by omega) (by omega)

theorem concrete : model.f [5,1,7,2] = 7 := by decide
#print axioms upper
#print axioms stairsValue
#print axioms model
#print axioms concrete
end LeanMathProofs.Range0701_0750.N0730

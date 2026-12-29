import Lean
/-! Chermak, Finite localities I, Definition 1.1,
https://arxiv.org/abs/1505.07786 . Word domain and partial product with
involutory inversion. Product totalization only constrained on domain.
A neutral element can be inserted at any position of a legal word. -/
namespace LeanMathProofs.Range0451_0500.N0458
def winv {A : Type} (inv : A→A) (w : List A) := w.reverse.map inv
structure PG (A : Type) where
  D : List A→Prop
  p : List A→A
  inv : A→A
  invol : ∀ x, inv (inv x)=x
  single : ∀ x, D [x] ∧ p [x]=x
  subword : ∀ u v, D (u++v)→D u ∧ D v
  contract : ∀ u v w, D (u++v++w)→D (u++[p v]++w) ∧ p (u++v++w)=p (u++[p v]++w)
  inverse : ∀ w, D w→D (winv inv w++w) ∧ p (winv inv w++w)=p []
variable {A : Type} (P : PG A)
theorem insertUnit (u w : List A) (h : P.D (u++w)) :
    P.D (u++[P.p []]++w) ∧ P.p (u++w)=P.p (u++[P.p []]++w) := by
  simpa only [List.append_nil] using P.contract u [] w (by simpa using h)
theorem leftInverse (x : A) : P.D [P.inv x,x] ∧ P.p [P.inv x,x]=P.p [] := by
  simpa [winv] using P.inverse [x] (P.single x).1
theorem invWordDomain (w : List A) (h : P.D w) : P.D (winv P.inv w) :=
  (P.subword _ _ (P.inverse w h).1).1
def isum : List Int→Int
  | []=>0
  | a::as=>a+isum as
theorem isumAppend (u v : List Int) : isum (u++v)=isum u+isum v := by
  induction u with
  | nil => simp [isum]
  | cons a as ih => simp [isum,ih,Int.add_assoc]
theorem isumInv (w : List Int) : isum (winv Int.neg w) = -isum w := by
  induction w with
  | nil => rfl
  | cons a as ih =>
    simp only [winv,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,isumAppend,isum]
    change isum (winv Int.neg as) + (-a + 0) = -(a + isum as)
    rw [ih]; omega
def model : PG Int where
  D := fun _=>True
  p := isum
  inv := Int.neg
  invol := by intro x; change -(-x)=x; omega
  single := by intro x; simp [isum]
  subword := by intros; trivial
  contract := by intro u v w _; simp [isumAppend,isum]
  inverse := by intro w _; constructor; trivial; rw [isumAppend,isumInv]; change -isum w+isum w=0; omega
#print axioms insertUnit
#print axioms leftInverse
#print axioms invWordDomain
#print axioms model
end LeanMathProofs.Range0451_0500.N0458

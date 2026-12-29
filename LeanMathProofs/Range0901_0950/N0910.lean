import Mathlib.Tactic
/-!
Ivan Chajda, *Pseudocomplemented directoids*, Comment. Math. Univ.
Carolinae 49(4) (2008), 533–539, Theorem 2 (D1–D3, P1–P4),
Lemma 2 and Lemma 3 (Glivenko equivalence).
https://cmuc.karlin.mff.cuni.cz/pdf/cmuc0804/chajdaiv.pdf
The operation is a chosen common lower bound, not assumed to be a meet.
-/
namespace LeanMathProofs.Range0901_0950.N0910

structure PCD (A : Type*) where
  m : A → A → A
  star : A → A
  zero : A
  idem : ∀ x, m x x=x
  comm : ∀ x y, m x y=m y x
  weak : ∀ x y z, m x (m (m x y) z)=m (m x y) z
  p1 : ∀ x, m x zero=zero
  p2 : ∀ x, m x (star zero)=x
  p3 : ∀ x y, m x (m (star x) y)=zero
  p4 : ∀ x y, (∀ z, m x (m y z)=zero) → m y (star x)=y

variable {A : Type*} (D : PCD A)
def Rel (x y : A) : Prop := D.m x y=x

theorem refl (x : A) : Rel D x x := D.idem x
theorem antisymm {x y : A} (h1 : Rel D x y) (h2 : Rel D y x) : x=y :=
  h1.symm.trans ((D.comm x y).trans h2)

theorem trans {x y z : A} (h1 : Rel D x y) (h2 : Rel D y z) : Rel D x z := by
  unfold Rel at *
  have h := D.weak z y x
  rw [D.comm z y,h2,D.comm y x,h1,D.comm z x] at h
  exact h

theorem lowerL (x y : A) : Rel D (D.m x y) x := by
  unfold Rel
  rw [D.comm (D.m x y) x]
  simpa only [D.idem] using D.weak x x y

theorem lowerR (x y : A) : Rel D (D.m x y) y := by
  rw [D.comm x y]
  exact lowerL D y x

theorem zero_le (x : A) : Rel D D.zero x := by unfold Rel; rw [D.comm,D.p1]
theorem le_zeroStar (x : A) : Rel D x (D.star D.zero) := D.p2 x

def Orth (x y : A) : Prop := ∀ t, Rel D t x → Rel D t y → t=D.zero

theorem orth_symm {x y : A} (h : Orth D x y) : Orth D y x :=
  fun t ht1 ht2 => h t ht2 ht1

/-- Pseudocomplement is the greatest element sharing only the zero lower bound. -/
theorem star_iff_orthogonal (x y : A) : Rel D y (D.star x) ↔ Orth D x y := by
  constructor
  · intro h t htx hty
    have htstar := trans D hty h
    unfold Rel at htstar htx
    have hh := D.p3 x t
    rw [D.comm (D.star x) t,htstar,D.comm x t,htx] at hh
    exact hh
  · intro h
    apply D.p4 x y
    intro z
    apply h (D.m x (D.m y z))
    · exact lowerL D _ _
    · exact trans D (lowerR D _ _) (lowerL D _ _)

theorem double_extensive (x : A) : Rel D x (D.star (D.star x)) :=
  (star_iff_orthogonal D _ _).mpr (orth_symm D ((star_iff_orthogonal D x (D.star x)).mp (refl D _)))

theorem antitone {x y : A} (h : Rel D x y) : Rel D (D.star y) (D.star x) := by
  apply (star_iff_orthogonal D _ _).mpr
  intro t htx htstar
  exact ((star_iff_orthogonal D y (D.star y)).mp (refl D _)) t (trans D htx h) htstar

theorem triple_star (x : A) : D.star (D.star (D.star x))=D.star x :=
  antisymm D (antitone D (double_extensive D x)) (double_extensive D (D.star x))

theorem star_top_zero : D.star (D.star D.zero)=D.zero := by
  exact ((star_iff_orthogonal D (D.star D.zero) (D.star (D.star D.zero))).mp (refl D _)) _
    (le_zeroStar D _) (refl D _)

/-- Glivenko class star(x)=star(y) has unique double-star-fixed greatest element. -/
theorem glivenko_maximal (x : A) :
    D.star (D.star (D.star x))=D.star x ∧
      ∀ y, D.star y=D.star x → Rel D y (D.star (D.star x)) := by
  refine ⟨triple_star D x,?_⟩
  intro y he
  rw [← he]
  exact double_extensive D y

theorem glivenko_unique_regular (x y : A) (h1 : D.star y=D.star x)
    (h2 : D.star (D.star y)=y) : y=D.star (D.star x) := by
  rw [← h1,h2]

/-- A bounded directed poset with 3 and 4 incomparable, deliberately choose 1
as their lower bound instead of the greater common lower bound 2. -/
def modelM (a b : Fin 6) : Fin 6 :=
  if (a=3 ∧ b=4) ∨ (a=4 ∧ b=3) then 1 else min a b
def modelStar (a : Fin 6) : Fin 6 := if a=0 then 5 else 0

def model : PCD (Fin 6) where
  m := modelM
  star := modelStar
  zero := 0
  idem := by decide +kernel
  comm := by decide +kernel
  weak := by decide +kernel
  p1 := by decide +kernel
  p2 := by decide +kernel
  p3 := by decide +kernel
  p4 := by decide +kernel

theorem model_nonassociative : model.m (model.m 3 4) 2 ≠ model.m 3 (model.m 4 2) := by
  decide +kernel

#print axioms refl
#print axioms antisymm
#print axioms trans
#print axioms lowerL
#print axioms lowerR
#print axioms zero_le
#print axioms le_zeroStar
#print axioms orth_symm
#print axioms star_iff_orthogonal
#print axioms double_extensive
#print axioms antitone
#print axioms triple_star
#print axioms star_top_zero
#print axioms glivenko_maximal
#print axioms glivenko_unique_regular
#print axioms model
#print axioms model_nonassociative
end LeanMathProofs.Range0901_0950.N0910

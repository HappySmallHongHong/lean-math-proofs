import Lean
/- Source: https://www.jams.jp/scm/contents/Vol-7-3/7-27.pdf
Georgescu–Iorgulescu pseudo-BCK axioms (a1–a6), as in Jun 2002.
Derive transitivity, antitonicity, right-zero neutral laws.
-/
namespace LeanMathProofs.Range0251_0300.N0260
structure PB (α : Type) where
  p : α → α → α
  q : α → α → α
  z : α
  le : α → α → Prop
  a1 : ∀ x y w, le (q (p x y) (p x w)) (p w y) ∧ le (p (q x y) (q x w)) (q w y)
  a2 : ∀ x y, le (p x (q x y)) y ∧ le (q x (p x y)) y
  refl : ∀ x, le x x
  least : ∀ x, le z x
  anti : ∀ x y, le x y → le y x → x=y
  iffP : ∀ x y, le x y ↔ p x y=z
  iffQ : ∀ x y, le x y ↔ q x y=z
theorem eqZero {α} (B : PB α) (x : α) (h : B.le x B.z) : x=B.z :=
  B.anti x B.z h (B.least x)
theorem antitone {α} (B : PB α) (x y w : α) (h : B.le x y) :
    B.le (B.p w y) (B.p w x) ∧ B.le (B.q w y) (B.q w x) := by
  have hp := B.a1 w y x
  rw [(B.iffP x y).mp h,(B.iffQ x y).mp h] at hp
  exact ⟨(B.iffQ _ _).mpr (eqZero B _ hp.1),(B.iffP _ _).mpr (eqZero B _ hp.2)⟩
theorem trans {α} (B : PB α) (x y w : α) (hxy : B.le x y) (hyw : B.le y w) : B.le x w := by
  have h := (antitone B y w x hyw).1
  rw [(B.iffP x y).mp hxy] at h
  exact (B.iffP _ _).mpr (eqZero B _ h)
theorem rightZero {α} (B : PB α) (x : α) : B.p x B.z=x ∧ B.q x B.z=x := by
  have h1 := B.a2 x x
  rw [(B.iffQ x x).mp (B.refl x),(B.iffP x x).mp (B.refl x)] at h1
  have h2 := B.a2 x B.z
  exact ⟨B.anti _ _ h1.1 ((B.iffQ _ _).mpr (eqZero B _ h2.2)),
         B.anti _ _ h1.2 ((B.iffP _ _).mpr (eqZero B _ h2.1))⟩
def witness : PB Bool where
  p x y := x && !y
  q x y := x && !y
  z := false
  le x y := x=false ∨ y=true
  a1 := by decide
  a2 := by decide
  refl := by decide
  least := by decide
  anti := by decide
  iffP := by decide
  iffQ := by decide
#print axioms antitone
#print axioms trans
#print axioms rightZero
#print axioms witness
end LeanMathProofs.Range0251_0300.N0260

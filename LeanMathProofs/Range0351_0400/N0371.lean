import Lean
/-! Normalized planar ternary ring, a coordinatization of an affine/projective plane.
Source: https://cage.ugent.be/~hvm/artikels/16.pdf#page=11 ;
normalization, unique third coordinate, unique intersection for different
slopes, and unique slope/intercept for distinct abscissae.
-/
namespace LeanMathProofs.Range0351_0400.N0371
structure PTR (A : Type) where
  zero : A
  one : A
  distinct : zero ≠ one
  T : A → A → A → A
  zeroFirst : ∀ m b, T zero m b=b
  zeroSecond : ∀ x b, T x zero b=b
  oneFirst : ∀ m, T one m zero=m
  oneSecond : ∀ x, T x one zero=x
  third : ∀ x m v, ∃ b, T x m b=v ∧ ∀ c, T x m c=v → c=b
  intersection : ∀ m n b c, m≠n → ∃ x, T x m b=T x n c ∧ ∀ y, T y m b=T y n c → y=x
  twoPoints : ∀ x y u v, x≠y → ∃ m b, T x m b=u ∧ T y m b=v ∧
    ∀ n c, T x n c=u → T y n c=v → n=m ∧ c=b

variable {A : Type} (P : PTR A)
theorem interceptCancellation (x m b c : A) (h : P.T x m b=P.T x m c) : b=c := by
  obtain ⟨w,_,hw⟩ := P.third x m (P.T x m b)
  exact (hw b rfl).trans (hw c h.symm).symm

theorem slopeCancellation (x m n : A) (hx : x≠P.zero)
    (h : P.T x m P.zero=P.T x n P.zero) : m=n := by
  apply Classical.byContradiction
  intro hc
  obtain ⟨w,_,hw⟩ := P.intersection m n P.zero P.zero hc
  have h0 : P.T P.zero m P.zero=P.T P.zero n P.zero := by rw [P.zeroFirst,P.zeroFirst]
  exact hx ((hw x h).trans (hw P.zero h0).symm)

def model : PTR Bool where
  zero := false
  one := true
  distinct := by decide
  T := fun x m b => Bool.xor (x && m) b
  zeroFirst := by decide
  zeroSecond := by decide
  oneFirst := by decide
  oneSecond := by decide
  third := by decide
  intersection := by decide
  twoPoints := by decide

#print axioms interceptCancellation
#print axioms slopeCancellation
#print axioms model
end LeanMathProofs.Range0351_0400.N0371

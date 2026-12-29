import Mathlib
namespace LeanMathProofs.Range1651_1700.N1666
/- Curran, EJGTA 14(1) (2026), Proposition 2.1: order-plus-one
complement preserves bijective labeling and changes each face sum to
4mn+4−S. Explicit positive label interval, arbitrary face family. -/
def labelComplement (N : ℕ) (x : ℤ) : ℤ := N+1-x

theorem complement_involution (N : ℕ) (x : ℤ) :
    labelComplement N (labelComplement N x) = x := by simp [labelComplement]

theorem complement_range (N : ℕ) (x : ℤ) (hx : 1 ≤ x ∧ x ≤ N) :
    1 ≤ labelComplement N x ∧ labelComplement N x ≤ N := by
  unfold labelComplement
  omega

theorem face_complement {V : Type*} [DecidableEq V] (m n : ℕ)
    (f : V → ℤ) (faces : Finset (Finset V)) (S : ℤ)
    (hcard : ∀ F ∈ faces, F.card = 4)
    (hsum : ∀ F ∈ faces, ∑ v ∈ F, f v = S) :
    ∀ F ∈ faces, ∑ v ∈ F, labelComplement (m*n) (f v) = 4*(m:ℤ)*n+4-S := by
  intro F hF
  simp only [labelComplement, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard F hF, hsum F hF, Nat.cast_mul]
  ring

#print axioms complement_involution
#print axioms complement_range
#print axioms face_complement
end LeanMathProofs.Range1651_1700.N1666

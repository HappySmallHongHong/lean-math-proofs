import Mathlib
/-! Filaseta and Kalogirou, INTEGERS26A A10 Lemma2 Eq2, pp5–6. Finite integer coefficient consequence of reciprocal-product middle coefficient and evaluation at one: 0/1 amplitudes. Explicit homometric supports obtained by swapping a three-term factor. -/
namespace LeanMathProofs.Range1851_1900.N1864
theorem gap_nonneg (a : ℤ) : 0≤a^2-a := by
  by_cases h : a≤0
  · nlinarith [sq_nonneg a]
  · have z : 0≤a*(a-1) := mul_nonneg (by omega) (by omega)
    nlinarith
theorem binary_coeff {I : Type*} (s : Finset I) (a : I → ℤ)
    (h : ∑ i∈s,a i^2 = ∑ i∈s,a i) :
    ∀ i∈s, a i=0 ∨ a i=1 := by
  have h0 : ∑ i∈s, (a i^2-a i)=0 := by rw [Finset.sum_sub_distrib,h,sub_self]
  have hh := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => gap_nonneg (a i))).mp h0
  intro i hi
  have z := hh i hi
  have hz : a i*(a i-1)=0 := by nlinarith
  rcases mul_eq_zero.mp hz with h1|h1
  · exact Or.inl h1
  · exact Or.inr (by omega)
def diffCounts (A : Finset ℤ) (d : ℤ) :=
  ((A ×ˢ A).filter fun z=>z.1-z.2=d).card
def S : Finset ℤ := {0,1,3,8,9,11,20,21,23}
def T : Finset ℤ := {0,2,3,8,10,11,20,22,23}
theorem swapped (d : ℤ) (hd : -23≤d) (hd' : d≤23) :
    diffCounts S d=diffCounts T d := by
  interval_cases d <;> decide
theorem distinct_supports : S ≠ T ∧ S ≠ S.image (fun x=>23-x) ∧ T ≠ S.image (fun x=>23-x) := by decide
#print axioms LeanMathProofs.Range1851_1900.N1864.gap_nonneg
#print axioms LeanMathProofs.Range1851_1900.N1864.binary_coeff
#print axioms LeanMathProofs.Range1851_1900.N1864.swapped
#print axioms LeanMathProofs.Range1851_1900.N1864.distinct_supports
end LeanMathProofs.Range1851_1900.N1864

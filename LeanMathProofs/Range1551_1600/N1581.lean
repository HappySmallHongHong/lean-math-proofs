import Mathlib
open BigOperators
namespace LeanMathProofs.Range1551_1600.N1581
theorem unbiasedTotal {ι : Type*} (s : Finset ι) (p y : ι → ℝ)
    (hp : ∀ i∈s, p i≠0) :
    ∑ i∈s, p i*(y i/p i)=∑ i∈s, y i := by
  apply Finset.sum_congr rfl
  intro i hi
  field_simp [hp i hi]
theorem varianceFormula {ι : Type*} (s : Finset ι) (p y : ι → ℝ)
    (hp : ∀ i∈s, p i≠0) (hs : ∑ i∈s, p i=1) :
    (∑ i∈s, p i*(y i/p i-(∑ j∈s,y j))^2) =
      (∑ i∈s, (y i)^2/p i)-(∑ i∈s,y i)^2 := by
  let T := ∑ i∈s,y i
  change (∑ i∈s, p i*(y i/p i-T)^2)=(∑ i∈s,(y i)^2/p i)-T^2
  calc
    _ = ∑ i∈s, ((y i)^2/p i-2*T*y i + T^2*p i) := by
      apply Finset.sum_congr rfl
      intro i hi
      field_simp [hp i hi]; ring
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,hs]
      change (∑ i∈s,(y i)^2/p i)-2*T*T+T^2*1=_
      ring
theorem proportionalZeroVariance {ι : Type*} (s : Finset ι) (p y : ι → ℝ) (c : ℝ)
    (hp : ∀ i∈s, p i≠0) (hs : ∑ i∈s, p i=1) (hy : ∀ i∈s,y i=c*p i) :
    (∑ i∈s, p i*(y i/p i-(∑ j∈s,y j))^2)=0 := by
  have hY : (∑ j∈s,y j)=c := by
    calc
      _ = ∑ j∈s,c*p j := Finset.sum_congr rfl hy
      _ = _ := by rw [← Finset.mul_sum,hs,mul_one]
  rw [hY]
  apply Finset.sum_eq_zero
  intro i hi
  rw [hy i hi]
  field_simp [hp i hi]

#print axioms unbiasedTotal
#print axioms varianceFormula
#print axioms proportionalZeroVariance
end LeanMathProofs.Range1551_1600.N1581

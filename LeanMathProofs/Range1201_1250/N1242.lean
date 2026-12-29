import Mathlib.Tactic
namespace LeanMathProofs.Range1201_1250.N1242
/-! CMS COMC 2002 A8. For integer M≤1000, 10 of the integers 1..1000
divide M. Maximum M is 976; to rule out any larger M it suffices to
check the exact finite interval 977..1000. Computation of divisor count
is direct from the given sampling set. -/
def counts (n : ℕ) : ℕ := ((List.range 1000).filter (fun k => n%(k+1)==0)).length
set_option maxRecDepth 100000 in
theorem attain : counts 976=10 := by decide
set_option maxRecDepth 100000 in
theorem larger_not : ∀ k : Fin 24, counts (977+k.val) ≠ 10 := by decide
theorem maximum (m : ℕ) (hm : m≤1000) (hc : counts m=10) : m≤976 := by
  by_contra! h
  let k : Fin 24 := ⟨m-977,by omega⟩
  have he : 977+k.val=m := by simp [k]; omega
  exact larger_not k (he ▸ hc)
theorem maximum_integer (m : ℤ) (hm : m≤1000) (hc : counts m.natAbs=10) : m≤976 := by
  by_contra! hh
  have hnonneg : 0≤m := by omega
  have habs : (m.natAbs:ℤ)=m := Int.natAbs_of_nonneg hnonneg
  have hbound : m.natAbs≤1000 := by omega
  have hmax := maximum m.natAbs hbound hc
  omega
#print axioms maximum_integer
#print axioms attain
#print axioms larger_not
#print axioms maximum
end LeanMathProofs.Range1201_1250.N1242

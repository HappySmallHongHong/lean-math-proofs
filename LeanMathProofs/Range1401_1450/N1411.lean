import Mathlib
namespace LeanMathProofs.Range1401_1450.N1411
open Equiv
noncomputable def cycleCount {n : ℕ} (p : Equiv.Perm (Fin n)) : ℕ :=
  p.partition.parts.card
theorem reduced_unicellular_bounds (n g : ℕ) (hn : 0 < n)
    (σ α : Equiv.Perm (Fin n))
    (hv : cycleCount σ = 1) (hf : cycleCount (α⁻¹*σ) = 1)
    (hred : ∀ x, α x ≠ x)
    (hgenus : (n:ℤ)+2-2*g = cycleCount σ + cycleCount α + cycleCount (α⁻¹*σ)) :
    2*g+1 ≤ n ∧ n ≤ 4*g := by
  have hsu : α.support = Finset.univ := by
    ext x; simp [Equiv.Perm.mem_support, hred]
  have hs : α.cycleType.sum = n := by rw [Equiv.Perm.sum_cycleType,hsu]; simp
  have hc : cycleCount α = α.cycleType.card := by
    simp [cycleCount,Equiv.Perm.parts_partition,hsu]
  have hpos : 0 < α.cycleType.card := by
    by_contra h
    have hh : α.cycleType.card = 0 := by omega
    have he := Multiset.card_eq_zero.mp hh
    rw [he,Multiset.sum_zero] at hs
    omega
  have hbound : 2*α.cycleType.card ≤ n := by
    have hb : ∀ i ∈ α.cycleType, 2 ≤ i := fun i hi => Equiv.Perm.two_le_of_mem_cycleType hi
    have hh : ∀ (s : Multiset ℕ), (∀ i ∈ s, 2 ≤ i) → 2*s.card ≤ s.sum := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        intro h
        have h1 := h a (by simp)
        have h2 := ih (fun i hi => h i (by simp [hi]))
        simp only [Multiset.card_cons,Multiset.sum_cons]
        omega
    calc
      2*α.cycleType.card ≤ α.cycleType.sum := hh _ hb
      _ = n := hs
  rw [hv,hf,hc] at hgenus
  omega
#print axioms reduced_unicellular_bounds
end LeanMathProofs.Range1401_1450.N1411

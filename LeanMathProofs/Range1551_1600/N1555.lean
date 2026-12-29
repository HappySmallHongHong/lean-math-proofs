import Mathlib

open scoped BigOperators
namespace LeanMathProofs.Range1551_1600.N1555

-- Messegué–Miret, DML 18 (2026), Lemma 3.2, row-basis support counting sublemma.
theorem rowSupportBound (g m d : ℕ) (C : Fin g→Fin m→ℕ)
    (hr : ∀ i, ∑ j,C i j=d) (hc : ∀ j,∃ i,0<C i j) :
    m≤g*d := by
  have hcol : ∀ j,1≤∑ i,C i j := by
    intro j
    obtain ⟨i,hi⟩:=hc j
    have hle : C i j≤∑ k,C k j := Finset.single_le_sum (f := fun k : Fin g => C k j) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
    omega
  calc
    m=(∑ _j:Fin m,1) := by simp
    _ ≤ ∑ j:Fin m,∑ i:Fin g,C i j := Finset.sum_le_sum fun j _=>hcol j
    _ = ∑ i:Fin g,∑ j:Fin m,C i j := Finset.sum_comm
    _ = g*d := by simp [hr]

#print axioms rowSupportBound

end LeanMathProofs.Range1551_1600.N1555

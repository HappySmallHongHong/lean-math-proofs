import Mathlib
namespace LeanMathProofs.Range1451_1500.N1493
open scoped BigOperators
-- DML18 Prop2.2: restrictive degrees 1..4, n≥8.  Prove all
-- Erdős-Gallai inequalities (numerical half of the graphical criterion);
-- even sum rules out the unique troublesome n=8,k=3 configuration.
theorem erdos_gallai_small_degrees (k l : ℕ) (a b : ℕ → ℕ)
    (hn : 8 ≤ k+l)
    (_ha1 : ∀ i<k, 1≤a i) (ha4 : ∀ i<k,a i≤4)
    (hb1 : ∀ i<l, 1≤b i) (_hb4 : ∀ i<l,b i≤4)
    (hpar : Even ((∑ i ∈ Finset.range k,a i)+(∑ i ∈ Finset.range l,b i))) :
    (∑ i ∈ Finset.range k,a i) ≤ k*(k-1)+(∑ i ∈ Finset.range l,min (b i) k) := by
  let A := ∑ i ∈ Finset.range k,a i
  let B := ∑ i ∈ Finset.range l,min (b i) k
  change A ≤ k*(k-1)+B
  have hA : A≤4*k := by
    dsimp [A]
    calc
      _ ≤ ∑ _i ∈ Finset.range k,4 := Finset.sum_le_sum fun i hi => ha4 i (Finset.mem_range.mp hi)
      _ = 4*k := by simp [mul_comm]
  by_cases hk0 : k=0
  · subst k; simp [A,B]
  have hB : l≤B := by
    dsimp [B]
    calc
      l = ∑ _i ∈ Finset.range l,1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun i hi => le_min (hb1 i (Finset.mem_range.mp hi)) (by omega)
  by_cases hK : 5≤k
  · have hq : 4*k≤k*(k-1) := Nat.mul_le_mul_left k (by omega : 4≤k-1) |> fun h=>by simpa [mul_comm] using h
    omega
  by_cases hbad : k=3 ∧ l=5
  · obtain ⟨rfl,rfl⟩ := hbad
    change A≤3*(3-1)+B
    by_contra he
    have hA12 : A=12 := by omega
    have hB5 : B=5 := by omega
    have hb_eq (i : ℕ) (hi : i<5) : b i=1 := by
      by_contra hne
      have hmin : 2 ≤ min (b i) 3 := le_min (by have := hb1 i hi;omega) (by decide)
      have hsum : (∑ j ∈ Finset.range 5,min (b j) 3) ≥
          (∑ j ∈ (Finset.range 5).erase i,min (b j) 3)+min (b i) 3 := by
        rw [Finset.sum_erase_add _ _ (Finset.mem_range.mpr hi)]
      have hrest : 4 ≤ ∑ j ∈ (Finset.range 5).erase i,min (b j) 3 := by
        calc
          4 = ∑ _j ∈ (Finset.range 5).erase i,1 := by
            simp [Finset.card_erase_of_mem (Finset.mem_range.mpr hi)]
          _ ≤ _ := Finset.sum_le_sum fun j hj => le_min
            (hb1 j (Finset.mem_range.mp (Finset.mem_erase.mp hj).2)) (by decide)
      dsimp [B] at hB5
      omega
    have hbsum : (∑ i ∈ Finset.range 5,b i)=5 := by
      calc
        _ = ∑ i ∈ Finset.range 5,1 := Finset.sum_congr rfl fun i hi=>hb_eq i (Finset.mem_range.mp hi)
        _ = 5 := by simp
    change Even (A+∑ i ∈ Finset.range 5,b i) at hpar
    rw [hA12,hbsum] at hpar
    obtain ⟨z,hz⟩ := hpar
    omega
  · have hk1 : k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by omega
    rcases hk1 with rfl|rfl|rfl|rfl <;> omega
#print axioms erdos_gallai_small_degrees
end LeanMathProofs.Range1451_1500.N1493

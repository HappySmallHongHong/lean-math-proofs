import Mathlib
/-! INTEGERS26A A3 Lemma1 proof p4. Finite-tail residue admissibility in nested congruence class construction: every residue appears among first k entries, so some residue is missed when k<p. No infinite selection theorem. -/
namespace LeanMathProofs.Range1851_1900.N1893
def residues (N p : ℕ) (b : ℕ → ℕ) : Finset ℕ :=
  (Finset.range N).image (fun i=>b i%p)
theorem tail_subset (N k p : ℕ) (b : ℕ → ℕ) (hk : 0<k)
    (h : ∀ i : ℕ, k ≤ i → b i%p=b (k-1)%p) :
    residues N p b ⊆ residues k p b := by
  intro x hx
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hx
  by_cases z:i<k
  · exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr z,rfl⟩
  · exact Finset.mem_image.mpr ⟨k-1,Finset.mem_range.mpr (by omega), (h i (by omega)).symm⟩
theorem miss (N k p : ℕ) (b : ℕ → ℕ) (hk : 0<k) (hp : k<p)
    (h : ∀ i : ℕ, k ≤ i → b i%p=b (k-1)%p) :
    ∃ r<p, r∉residues N p b := by
  have hc : (residues N p b).card≤k := calc
    _ ≤ (residues k p b).card := Finset.card_le_card (tail_subset N k p b hk h)
    _ ≤ (Finset.range k).card := Finset.card_image_le
    _ = k := Finset.card_range k
  by_contra hn
  have sub : Finset.range p ⊆ residues N p b := by
    intro i hi
    by_contra hnot
    exact hn ⟨i,Finset.mem_range.mp hi,hnot⟩
  have hcard:=Finset.card_le_card sub
  simp at hcard
  omega
theorem witness : 3∉residues 6 5 (fun i=>if i=0 then 1 else 2) := by decide
#print axioms LeanMathProofs.Range1851_1900.N1893.tail_subset
#print axioms LeanMathProofs.Range1851_1900.N1893.miss
#print axioms LeanMathProofs.Range1851_1900.N1893.witness
end LeanMathProofs.Range1851_1900.N1893

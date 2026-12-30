import Mathlib
/-! Olsen–Rubio-Montiel–Silva-Ramírez, DML14 (2024) Thm3.3 p10 directed cycle diachromatic number. Exact complete 3-color and 4-color cyclic arc certificates and color pair cardinality obstruction. -/
namespace LeanMathProofs.Range1901_1950.N1918
def arcs (k : ℕ) (f : Fin k → ℕ) : Finset (ℕ × ℕ) :=
 Finset.univ.image (fun i => (f i, f ⟨(i.val+1)%k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩))
def target (q : ℕ) : Finset (ℕ × ℕ) := ((Finset.range q).product (Finset.range q)).filter (fun a => a.1 ≠ a.2)
def c6 : Fin 6 → ℕ := ![0,1,2,0,2,1]
def c12 : Fin 12 → ℕ := ![0,1,0,2,0,3,1,2,1,3,2,3]
theorem color6 : arcs 6 c6 = target 3 := by decide
theorem color12 : arcs 12 c12 = target 4 := by decide
theorem lower (k q : ℕ) (f : Fin k → ℕ) (h : target q ⊆ arcs k f) : (target q).card ≤ k := by
 exact (Finset.card_le_card h).trans (by simpa [arcs] using (Finset.card_image_le (s:=Finset.univ) (f:=fun i : Fin k => (f i,f ⟨(i.val+1)%k,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩))))
theorem six_max : ¬ ∃ f : Fin 6 → ℕ, target 4 ⊆ arcs 6 f := by
 rintro ⟨f,h⟩; have h' := lower 6 4 f h; have h4 : (target 4).card = 12 := by decide
 omega
#print axioms LeanMathProofs.Range1901_1950.N1918.color6
#print axioms LeanMathProofs.Range1901_1950.N1918.color12
#print axioms LeanMathProofs.Range1901_1950.N1918.lower
#print axioms LeanMathProofs.Range1901_1950.N1918.six_max
end LeanMathProofs.Range1901_1950.N1918

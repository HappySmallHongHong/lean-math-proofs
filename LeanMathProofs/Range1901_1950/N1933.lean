import Mathlib
/-! DML15 (2025) Theorem1.2 p53, Boolean intervals in finite Coxeter weak order. Explicit dihedral type C2/B2 two-chain weak order, all interval-cardinal tests and rank count. -/
namespace LeanMathProofs.Range1901_1950.N1933
def rank : Fin 8 → ℕ := ![0,1,1,2,2,3,3,4]
def chainA : Finset (Fin 8) := {0,1,3,5,7}
def chainB : Finset (Fin 8) := {0,2,4,6,7}
def le (x y : Fin 8) : Prop := rank x≤rank y ∧ ((x∈chainA∧y∈chainA)∨(x∈chainB∧y∈chainB))
instance (x y : Fin 8) : Decidable (le x y) := by unfold le; infer_instance
def interval (x y : Fin 8) : Finset (Fin 8) := Finset.univ.filter (fun z=>le x z ∧ le z y)
def good (x y : Fin 8) : Prop := le x y ∧ (interval x y).card = 2^(rank y-rank x)
instance (x y : Fin 8) : Decidable (good x y) := by unfold good; infer_instance
def ct (k : ℕ) : ℕ := ((Finset.univ : Finset (Fin 8×Fin 8)).filter (fun p=>good p.1 p.2 ∧ rank p.2-rank p.1=k)).card
theorem interval_class : ∀ x y : Fin 8, good x y ↔ le x y ∧ rank y-rank x≤1 := by decide
theorem exact_counts : ct 0=8 ∧ ct 1=8 ∧ ct 2=0 ∧ ct 3=0 ∧ ct 4=0 := by decide
theorem coxeter_formula : ∀ k : Fin 5, ct k.val = ((![1,2,0,0,0] : Fin 5→ℕ) k)*8/2^k.val := by decide
-- Right multiplication by the alternating simple reflections in the eight-element dihedral group.
def s : Fin 8 → Fin 8 := ![1,0,4,5,2,3,7,6]
def t : Fin 8 → Fin 8 := ![2,3,0,1,6,7,4,5]
theorem generators : (∀ x : Fin 8, s (s x)=x ∧ t (t x)=x) ∧ (∀ x : Fin 8, (s ∘ t)^[4] x=x) := by decide
theorem covers : ∀ x y : Fin 8, le x y ∧ rank y=rank x+1 ↔ ((y=s x ∨ y=t x) ∧ rank y=rank x+1) := by decide
#print axioms LeanMathProofs.Range1901_1950.N1933.interval_class
#print axioms LeanMathProofs.Range1901_1950.N1933.exact_counts
#print axioms LeanMathProofs.Range1901_1950.N1933.coxeter_formula
#print axioms LeanMathProofs.Range1901_1950.N1933.generators
#print axioms LeanMathProofs.Range1901_1950.N1933.covers
end LeanMathProofs.Range1901_1950.N1933

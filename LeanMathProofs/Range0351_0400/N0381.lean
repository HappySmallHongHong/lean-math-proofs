import Lean
/-! Seidel two-graphs: Brouwer and Haemers, Spectra of Graphs, section on
two-graphs, https://citeseerx.ist.psu.edu/document?doi=8d952820b03b6688ce2a62a8e0fe1842691e079c&repid=rep1&type=pdf#page=161 .
The four-set parity law is written in Boolean form. Reconstruct all triples
from their incidences with a fixed base vertex (a switching representative).
-/
namespace LeanMathProofs.Range0351_0400.N0381
structure TG (V : Type) where
  nonempty : Nonempty V
  t : V → V → V → Bool
  swap12 : ∀ a b c, t a b c = t b a c
  swap23 : ∀ a b c, t a b c = t a c b
  repeatZero : ∀ a b, t a a b = false
  parity : ∀ a b c d, Bool.xor (Bool.xor (t a b c) (t a b d))
    (Bool.xor (t a c d) (t b c d)) = false

variable {V : Type} (T : TG V)
def edge (v a b : V) := T.t v a b

theorem reconstruct (v a b c : V) :
    T.t a b c = Bool.xor (Bool.xor (edge T v a b) (edge T v a c)) (edge T v b c) := by
  have h := T.parity v a b c
  unfold edge
  cases h1 : T.t v a b <;> cases h2 : T.t v a c <;> cases h3 : T.t v b c <;>
    cases h4 : T.t a b c <;> simp_all

theorem edgeSymm (v a b : V) : edge T v a b = edge T v b a := T.swap23 v a b

def model : TG (Fin 4) where
  nonempty := ⟨0⟩
  t := fun a b c => decide (a ≠ b ∧ a ≠ c ∧ b ≠ c)
  swap12 := by decide
  swap23 := by decide
  repeatZero := by decide
  parity := by decide

#print axioms reconstruct
#print axioms edgeSymm
#print axioms model
end LeanMathProofs.Range0351_0400.N0381

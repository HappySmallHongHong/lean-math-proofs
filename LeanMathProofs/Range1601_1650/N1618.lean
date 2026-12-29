import Mathlib
namespace LeanMathProofs.Range1601_1650.N1618
/- Huang and Guo, EJGTA 2026 Lemma 2.4. Four neighbors of a
claw-free vertex, at most two internal edges; matching conclusion. -/
def count (a b c d e f : Bool) : ℕ :=
  a.toNat+b.toNat+c.toNat+d.toNat+e.toNat+f.toNat

theorem two_disjoint_triangles (a b c d e f : Bool)
    (h1 : a || b || d) (h2 : a || c || e)
    (h3 : b || c || f) (h4 : d || e || f)
    (hbound : count a b c d e f ≤ 2) :
    (a ∧ ¬b ∧ ¬c ∧ ¬d ∧ ¬e ∧ f) ∨
    (¬a ∧ b ∧ ¬c ∧ ¬d ∧ e ∧ ¬f) ∨
    (¬a ∧ ¬b ∧ c ∧ d ∧ ¬e ∧ ¬f) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    simp_all [count]

#print axioms two_disjoint_triangles
end LeanMathProofs.Range1601_1650.N1618

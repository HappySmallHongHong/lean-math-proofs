import Mathlib
namespace LeanMathProofs.Range1651_1700.N1664
/- Kriel and Mphako-Banda, EJGTA 14(1), Proposition 2.9: the cycle
mincut family comprises two-element subsets; intersections give line
graph adjacency under the edge-to-vertex labeling. Family assumption
explicit; no cycle connectivity theorem. -/
variable {V W : Type*} [DecidableEq V] [DecidableEq W]
def Pairs (V : Type*) [DecidableEq V] := {s : Finset V // s.card = 2}
def adjacent (a b : Pairs V) : Prop := a ≠ b ∧ (a.val ∩ b.val).Nonempty

def relabel (e : V ≃ W) : Pairs V ≃ Pairs W where
  toFun s := ⟨s.val.map e.toEmbedding, by simp [s.property]⟩
  invFun s := ⟨s.val.map e.symm.toEmbedding, by simp [s.property]⟩
  left_inv s := by
    apply Subtype.ext
    ext x
    simp
  right_inv s := by
    apply Subtype.ext
    ext x
    simp

theorem relabel_intersections (e : V ≃ W) (a b : Pairs V) :
    adjacent (relabel e a) (relabel e b) ↔ adjacent a b := by
  constructor
  · rintro ⟨hne,hint⟩
    refine ⟨fun h => hne (congrArg (relabel e) h), ?_⟩
    obtain ⟨x,hx⟩ := hint
    have h1 := (Finset.mem_inter.mp hx).1
    have h2 := (Finset.mem_inter.mp hx).2
    change x ∈ a.val.map e.toEmbedding at h1
    change x ∈ b.val.map e.toEmbedding at h2
    exact ⟨e.symm x, Finset.mem_inter.mpr ⟨by simpa using h1,by simpa using h2⟩⟩
  · rintro ⟨hne,hint⟩
    refine ⟨fun h => hne ((relabel e).injective h), ?_⟩
    obtain ⟨x,hx⟩ := hint
    have h1 := (Finset.mem_inter.mp hx).1
    have h2 := (Finset.mem_inter.mp hx).2
    refine ⟨e x, Finset.mem_inter.mpr ⟨?_,?_⟩⟩
    · change e x ∈ a.val.map e.toEmbedding
      simpa using h1
    · change e x ∈ b.val.map e.toEmbedding
      simpa using h2

#print axioms relabel_intersections
end LeanMathProofs.Range1651_1700.N1664

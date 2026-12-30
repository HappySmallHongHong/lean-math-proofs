import Mathlib
/-! Beasley JCMCC128-03, PDF p3 §3, source-local corrections.
χ₂ is defined by distance EXACTLY 2. K1,3 requires 3 colors
and K3 requires 1, unlike the two printed assertions. No claim
about the global linear-preserver theorem. -/
namespace LeanMathProofs.Corrections.C0065
def distTwo {n : Nat} (adj : Fin n → Fin n → Prop) (a b : Fin n) : Prop :=
  a≠b ∧ ¬adj a b ∧ ∃ c, adj a c ∧ adj c b
def valid {n k : Nat} (adj : Fin n → Fin n → Prop) (f : Fin n → Fin k) :=
  ∀ a b, distTwo adj a b → f a≠f b
def star (a b : Fin 4) : Prop := (a=0 ∧ b≠0) ∨ (b=0 ∧ a≠0)
def complete (a b : Fin 3) : Prop := a≠b
theorem leaf_pairs : distTwo star 1 2 ∧ distTwo star 1 3 ∧ distTwo star 2 3 := by
  unfold distTwo star
  constructor
  · exact ⟨by decide,by decide,⟨0,by decide,by decide⟩⟩
  constructor
  · exact ⟨by decide,by decide,⟨0,by decide,by decide⟩⟩
  · exact ⟨by decide,by decide,⟨0,by decide,by decide⟩⟩
theorem star_no_two (f : Fin 4 → Fin 2) : ¬valid star f := by
  intro h
  have h12 := h 1 2 leaf_pairs.1
  have h13 := h 1 3 leaf_pairs.2.1
  have h23 := h 2 3 leaf_pairs.2.2
  have v12 : (f 1).val ≠ (f 2).val := fun h => h12 (Fin.ext h)
  have v13 : (f 1).val ≠ (f 3).val := fun h => h13 (Fin.ext h)
  have v23 : (f 2).val ≠ (f 3).val := fun h => h23 (Fin.ext h)
  have a := (f 1).isLt
  have b := (f 2).isLt
  have c := (f 3).isLt
  omega
def star3 (v : Fin 4) : Fin 3 := ⟨(v.val+2)%3, by omega⟩
theorem star_three : valid star star3 := by
  intro a b h
  fin_cases a <;> fin_cases b <;> simp [distTwo,star,star3] at *
theorem triangle_one : valid complete (fun _ => (0 : Fin 1)) := by
  intro a b h
  exact False.elim (h.2.1 h.1)
theorem triangle_has_three_edges : complete 0 1 ∧ complete 1 2 ∧ complete 2 0 := by unfold complete; decide
#print axioms LeanMathProofs.Corrections.C0065.leaf_pairs
#print axioms LeanMathProofs.Corrections.C0065.star_no_two
#print axioms LeanMathProofs.Corrections.C0065.star_three
#print axioms LeanMathProofs.Corrections.C0065.triangle_one
#print axioms LeanMathProofs.Corrections.C0065.triangle_has_three_edges
end LeanMathProofs.Corrections.C0065

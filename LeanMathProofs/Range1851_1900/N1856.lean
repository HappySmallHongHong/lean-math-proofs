import Mathlib
/-! Dobrynin et al., DML17 57–63 Theorem2.1 (case3). Two disjoint dominating non-restrained blocks force all other blocks to have no valid restrained-coalition partner; precise local graph argument. -/
namespace LeanMathProofs.Range1851_1900.N1856
variable {V : Type*} (adj : V → V → Prop)
def dominates (A : Set V) : Prop := ∀ v, v∉A → ∃ u∈A, adj v u
def restrained (A : Set V) : Prop := dominates adj A ∧ ∀ v, v∉A → ∃ u∉A, adj v u
theorem witness_cross (A B : Set V) (hAB : Disjoint A B)
    (hA : dominates adj A) (v : V) (_hV : v∉B) (hN : ∀ u, adj v u → u∈B) :
    v∈A := by
  by_contra hn
  obtain ⟨u,hu,hadj⟩:=hA v hn
  exact Set.disjoint_left.mp hAB hu (hN u hadj)
theorem blocked_partner (A B C : Set V) (hAB : Disjoint A B)
    (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hA : dominates adj A) (hB : dominates adj B)
    (v u : V) (hv : v∉A) (hu : u∉B)
    (hV : ∀ w, adj v w → w∈A) (hU : ∀ w, adj u w → w∈B) :
    ¬ restrained adj (A∪C) ∧ ¬ restrained adj (B∪C) := by
  have hvB := witness_cross adj B A hAB.symm hB v hv hV
  have huA := witness_cross adj A B hAB hA u hu hU
  constructor
  · intro h
    have z : v∉A∪C := fun hmem => hmem.elim hv (Set.disjoint_left.mp hBC hvB)
    obtain ⟨w,hw,ha⟩:=h.2 v z
    exact hw (Or.inl (hV w ha))
  · intro h
    have z : u∉B∪C := fun hmem => hmem.elim hu (Set.disjoint_left.mp hAC huA)
    obtain ⟨w,hw,ha⟩:=h.2 u z
    exact hw (Or.inl (hU w ha))
theorem no_third_partner (A B C D : Set V) (hAB : Disjoint A B)
    (hBC : Disjoint B C) (hBD : Disjoint B D)
    (hAC : Disjoint A C) (hAD : Disjoint A D)
    (hB : dominates adj B) (v : V) (hv : v∉A)
    (hV : ∀ w, adj v w → w∈A) :
    ¬ restrained adj (C∪D) := by
  have hvB := witness_cross adj B A hAB.symm hB v hv hV
  intro h
  have z : v∉C∪D := fun hh => hh.elim (Set.disjoint_left.mp hBC hvB) (Set.disjoint_left.mp hBD hvB)
  obtain ⟨w,hw,ha⟩:=h.1 v z
  exact hw.elim (Set.disjoint_left.mp hAC (hV w ha)) (Set.disjoint_left.mp hAD (hV w ha))
#print axioms LeanMathProofs.Range1851_1900.N1856.witness_cross
#print axioms LeanMathProofs.Range1851_1900.N1856.blocked_partner
#print axioms LeanMathProofs.Range1851_1900.N1856.no_third_partner
end LeanMathProofs.Range1851_1900.N1856

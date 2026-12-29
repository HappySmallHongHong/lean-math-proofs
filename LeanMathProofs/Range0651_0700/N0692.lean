import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Basic
/-! Cameron partial quadrangles, from Bamberg, De Clerck, Durante,
Intriguing sets in partial quadrangles, §1:
https://cage.ugent.be/geometry/Files/287/IntriguingSetsofPQfinal.pdf.
Finite point-line model with distinct point adjacency.
-/
namespace LeanMathProofs.Range0651_0700.N0692
variable {P L : Type*} [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
variable (I : P → L → Prop) [DecidableRel I]
def Adj (p q : P) : Prop := p ≠ q ∧ ∃ l : L, I p l ∧ I q l
instance (p q : P) : Decidable (Adj I p q) :=
  inferInstanceAs (Decidable (p ≠ q ∧ ∃ l : L, I p l ∧ I q l))
def points (l : L) : Finset P := Finset.univ.filter fun p => I p l
def lines (p : P) : Finset L := Finset.univ.filter fun l => I p l
def common (p q : P) : Finset P := Finset.univ.filter fun r => Adj I p r ∧ Adj I q r

structure IsPartialQuadrangle (s t μ : ℕ) : Prop where
  inhabitedP : Nonempty P
  inhabitedL : Nonempty L
  spos : 1 ≤ s
  tpos : 1 ≤ t
  unique_line : ∀ p q : P, p ≠ q → ∀ l m : L,
    I p l → I q l → I p m → I q m → l = m
  point_count : ∀ l, (points I l).card = s+1
  line_count : ∀ p, (lines I p).card = t+1
  at_most_one : ∀ p l, ¬ I p l → ∀ q r, I q l → I r l → Adj I p q → Adj I p r → q = r
  common_nonadj : ∀ p q, p ≠ q → ¬ Adj I p q → (common I p q).card = μ

omit [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L] [DecidableRel I] in
theorem adj_symm {p q : P} (h : Adj I p q) : Adj I q p :=
  ⟨h.1.symm, by obtain ⟨l,hp,hq⟩ := h.2; exact ⟨l,hq,hp⟩⟩

-- Geometric derivation of the strongly regular parameter λ=s−1:
-- common neighbors of a collinear pair are exactly the other points on their line.
omit [DecidableEq L] in
theorem common_adjacent {s t μ : ℕ} (h : IsPartialQuadrangle I s t μ)
    {p q : P} (hpq : Adj I p q) : (common I p q).card = s-1 := by
  obtain ⟨hne,l,hpl,hql⟩ := hpq
  have he : common I p q = ((points I l).erase p).erase q := by
    ext r
    simp only [common,points,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase]
    constructor
    · rintro ⟨hpr,hqr⟩
      have hr : I r l := by
        by_contra hrn
        exact hne (h.at_most_one r l hrn p q hpl hql (adj_symm I hpr) (adj_symm I hqr))
      exact ⟨hqr.1.symm,hpr.1.symm,hr⟩
    · rintro ⟨hrq,hrp,hrl⟩
      exact ⟨⟨hrp.symm,l,hpl,hrl⟩,⟨hrq.symm,l,hql,hrl⟩⟩
  have hp : p ∈ points I l := by simp [points,hpl]
  have hq : q ∈ (points I l).erase p := by simp [points,hql,hne.symm]
  rw [he,Finset.card_erase_of_mem hq,Finset.card_erase_of_mem hp,h.point_count]
  omega

-- Five-cycle incidence, PQ(1,1,1), not a generalized quadrangle.
def cycleI (p l : Fin 5) : Prop := p = l ∨ p = l+1
instance : DecidableRel cycleI := fun p l => inferInstanceAs (Decidable (p=l ∨ p=l+1))
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem cycle_model : IsPartialQuadrangle cycleI 1 1 1 where
  inhabitedP := ⟨0⟩
  inhabitedL := ⟨0⟩
  spos := by decide
  tpos := by decide
  unique_line := by unfold cycleI; decide
  point_count := by unfold points; decide
  line_count := by unfold lines; decide
  at_most_one := by decide
  common_nonadj := by unfold common; decide

theorem proper_example : ¬ cycleI 0 2 ∧ ¬ ∃ q, cycleI q 2 ∧ Adj cycleI 0 q := by
  unfold cycleI
  decide

#print axioms common_adjacent
#print axioms cycle_model
#print axioms proper_example
end LeanMathProofs.Range0651_0700.N0692

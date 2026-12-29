import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
/-! Debroey–Thas semipartial geometries, as defined in De Clerck &
Van Maldeghem, Some Classes of Rank 2 Geometries, §2.1,
https://cage.ugent.be/~hvm/artikels/42.pdf .
The proper (2,2,2,4) example is the nonisotropic points and exterior lines
of the elliptic quadric in PG(3,2), represented by its actual finite incidence table.
-/
namespace LeanMathProofs.Range0751_0800.N0755
variable {P L : Type*} [Fintype P] [Fintype L] [DecidableEq P] [DecidableEq L]
variable (I : P → L → Prop) [DecidableRel I]
def Adj (p q : P) : Prop := p≠q ∧ ∃ l, I p l ∧ I q l
instance (p q : P) : Decidable (Adj I p q) :=
  inferInstanceAs (Decidable (p≠q ∧ ∃ l, I p l ∧ I q l))
def points (l : L) : Finset P := Finset.univ.filter fun p => I p l
def lines (p : P) : Finset L := Finset.univ.filter fun l => I p l
def onLineAdjacent (p : P) (l : L) : Finset P := (points I l).filter fun q => Adj I p q
def common (p q : P) : Finset P := Finset.univ.filter fun r => Adj I p r ∧ Adj I q r

structure IsSPG (s t a μ : ℕ) : Prop where
  inhabitP : Nonempty P
  inhabitL : Nonempty L
  spos : 1≤s
  tpos : 1≤t
  apos : 1≤a
  mupos : 1≤μ
  unique_line : ∀ p q : P, p≠q → ∀ l m : L,
    I p l → I q l → I p m → I q m → l=m
  point_count : ∀ l, (points I l).card=s+1
  line_count : ∀ p, (lines I p).card=t+1
  antiflag : ∀ p l, ¬ I p l →
    (onLineAdjacent I p l).card=0 ∨ (onLineAdjacent I p l).card=a
  common_nonadj : ∀ p q, p≠q → ¬ Adj I p q → (common I p q).card=μ

-- Standard parameter bound: for a noncollinear pair, cover the common
-- neighbors by the lines through the first point, each with at most α
-- points collinear with the second point.
omit [DecidableEq L] in
theorem mu_bound {s t a μ : ℕ} (h : IsSPG I s t a μ)
    {p q : P} (hpq : p≠q) (hn : ¬ Adj I p q) : μ≤(t+1)*a := by
  classical
  have hs : common I p q ⊆ (lines I p).biUnion (onLineAdjacent I q) := by
    intro r hr
    have ⟨hp, hq⟩ := (Finset.mem_filter.mp hr).2
    obtain ⟨_,l,hpl,hrl⟩ := hp
    exact Finset.mem_biUnion.mpr ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hpl⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hrl⟩,hq⟩⟩
  have hb : ((lines I p).biUnion (onLineAdjacent I q)).card ≤ (lines I p).card*a := by
    apply Finset.card_biUnion_le_card_mul
    intro l hl
    have hpl := (Finset.mem_filter.mp hl).2
    have hql : ¬ I q l := fun he => hn ⟨hpq,l,hpl,he⟩
    rcases h.antiflag q l hql with he|he <;> omega
  have hh := (Finset.card_le_card hs).trans hb
  rwa [h.common_nonadj p q hpq hn,h.line_count] at hh

def lineTable : Fin 10 → List ℕ := fun l =>
  match l.val with
  | 0 => [0,2,3]
  | 1 => [0,5,6]
  | 2 => [0,8,9]
  | 3 => [1,4,7]
  | 4 => [1,5,8]
  | 5 => [1,6,9]
  | 6 => [2,4,8]
  | 7 => [2,5,7]
  | 8 => [3,4,9]
  | _ => [3,6,7]
def inc (p l : Fin 10) : Prop := p.val ∈ lineTable l
instance : DecidableRel inc := fun p l => inferInstanceAs (Decidable (p.val ∈ lineTable l))

set_option maxRecDepth 10000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 5000000 in
theorem quadric_model : IsSPG inc 2 2 2 4 where
  inhabitP := ⟨0⟩
  inhabitL := ⟨0⟩
  spos := by decide
  tpos := by decide
  apos := by decide
  mupos := by decide
  unique_line := by decide
  point_count := by decide
  line_count := by decide
  antiflag := by decide
  common_nonadj := by decide

-- A genuine zero anti-flag and a nonzero α=2 anti-flag in the model.
set_option synthInstance.maxSize 4096 in
theorem proper_example :
    (∃ p l, ¬ inc p l ∧ (onLineAdjacent inc p l).card=0) ∧
    (∃ p l, ¬ inc p l ∧ (onLineAdjacent inc p l).card=2) := by decide

#print axioms mu_bound
#print axioms quadric_model
#print axioms proper_example
end LeanMathProofs.Range0751_0800.N0755

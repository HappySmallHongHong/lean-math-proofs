import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Basic
/-! Semiaffine linear spaces, Batten–Beutelspacher, The Theory of Finite Linear
Spaces, §4, https://doi.org/10.1017/CBO9780511666919.006 .
The incidence formulation includes two-point lines. A punctured projective
plane is semiaffine; this verifies the construction, not the classification.
-/
namespace LeanMathProofs.Range0751_0800.N0756
variable {P L : Type*} (I : P → L → Prop)

def Meet (l m : L) := ∃ p, I p l ∧ I p m
def Triangle := ∃ p q r : P, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
  ¬ ∃ l, I p l ∧ I q l ∧ I r l

structure IsSemiaffine : Prop where
  line_two : ∀ l : L, ∃ p q : P, p ≠ q ∧ I p l ∧ I q l
  pair_line : ∀ p q : P, p ≠ q → ∃ l : L, I p l ∧ I q l
  pair_unique : ∀ p q : P, p ≠ q → ∀ l m : L,
    I p l → I q l → I p m → I q m → l = m
  triangle : Triangle I
  semi : ∀ p : P, ∀ l : L, ¬ I p l → ∀ m n : L,
    I p m → I p n → ¬ Meet I l m → ¬ Meet I l n → m = n

def Puncture (o : P) (p : {p : P // p ≠ o}) (l : L) := I p.val l

-- The generic puncturing argument: any parallel to l through p must
-- meet l in the deleted point, hence is the unique line through p and o.
theorem puncture_semiaffine (o : P)
    (hpair : ∀ p q : P, p ≠ q → ∃ l : L, I p l ∧ I q l)
    (hunique : ∀ p q : P, p ≠ q → ∀ l m : L,
      I p l → I q l → I p m → I q m → l = m)
    (hmeet : ∀ l m : L, ∃ p, I p l ∧ I p m)
    (htwo : ∀ l : L, ∃ p q : P, p ≠ q ∧ p ≠ o ∧ q ≠ o ∧ I p l ∧ I q l)
    (htriangle : Triangle (Puncture I o)) : IsSemiaffine (Puncture I o) := by
  classical
  constructor
  · intro l
    obtain ⟨p,q,hpq,hpo,hqo,hpl,hql⟩ := htwo l
    exact ⟨⟨p,hpo⟩,⟨q,hqo⟩,fun h => hpq (congrArg Subtype.val h),hpl,hql⟩
  · intro p q hpq
    exact hpair p.val q.val (fun h => hpq (Subtype.ext h))
  · intro p q hpq l m hpl hql hpm hqm
    exact hunique p.val q.val (fun h => hpq (Subtype.ext h)) l m hpl hql hpm hqm
  · exact htriangle
  · intro p l _ m n hpm hpn hm hn
    obtain ⟨a,hal,ham⟩ := hmeet l m
    obtain ⟨b,hbl,hbn⟩ := hmeet l n
    have ha : a=o := by by_contra h; exact hm ⟨⟨a,h⟩,hal,ham⟩
    have hb : b=o := by by_contra h; exact hn ⟨⟨b,h⟩,hbl,hbn⟩
    exact hunique p.val o p.property m n hpm (ha ▸ ham) hpn (hb ▸ hbn)

-- The punctured Fano plane: three 2-point and four 3-point lines.
def model (p : Fin 6) (l : Fin 7) : Prop :=
  (l=0 ∧ (p=0 ∨ p=1)) ∨
  (l=1 ∧ (p=2 ∨ p=3)) ∨
  (l=2 ∧ (p=4 ∨ p=5)) ∨
  (l=3 ∧ (p=0 ∨ p=2 ∨ p=4)) ∨
  (l=4 ∧ (p=0 ∨ p=3 ∨ p=5)) ∨
  (l=5 ∧ (p=1 ∨ p=2 ∨ p=5)) ∨
  (l=6 ∧ (p=1 ∨ p=3 ∨ p=4))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 4096 in
theorem punctured_fano : IsSemiaffine model where
  line_two := by unfold model; decide
  pair_line := by unfold model; decide
  pair_unique := by unfold model; decide
  triangle := by unfold Triangle model; decide
  semi := by unfold Meet model; decide

theorem not_projective : ¬ Meet model 0 1 := by unfold Meet model; decide

set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 4096 in
theorem not_affine : ¬ ∃ m : Fin 7, model 1 m ∧ ¬ Meet model 3 m := by
  unfold Meet model
  decide

#print axioms puncture_semiaffine
#print axioms punctured_fano
#print axioms not_projective
#print axioms not_affine
end LeanMathProofs.Range0751_0800.N0756

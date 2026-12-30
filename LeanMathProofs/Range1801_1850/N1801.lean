import Mathlib
/-! JCMCC129-02 Theorems3.3–3.4 PDF pp12–13: actual source
lower-bound colorings K5 red star/blue K4 (R(P3+P2)≥6);
K6 red join K2 to independent4, blue K4, no three disjoint red copies.
Conditional edge-cardinality step from source copy disjointness. -/
namespace LeanMathProofs.Range1801_1850.N1801
def red5 (a b : Nat) : Prop := a≠b ∧ (a=0 ∨ b=0)
def blue5 (a b : Nat) : Prop := a≠b ∧ a>0 ∧ b>0
def red6 (a b : Nat) : Prop := a≠b ∧ (a<2 ∨ b<2)
def blue6 (a b : Nat) : Prop := a≠b ∧ a≥2 ∧ b≥2
def distinct5 (a b c d e : Nat) : Prop := a≠b ∧ a≠c ∧ a≠d ∧ a≠e ∧ b≠c ∧ b≠d ∧ b≠e ∧ c≠d ∧ c≠e ∧ d≠e
theorem lower6_red (a b c d e : Nat) (h : distinct5 a b c d e) :
    ¬ (red5 a b ∧ red5 b c ∧ red5 d e) := by unfold distinct5 at h; unfold red5; omega
theorem lower6_blue (a b c d e : Nat) (h : distinct5 a b c d e)
    (ha : a<5) (hb : b<5) (hc : c<5) (hd : d<5) (he : e<5) :
    ¬ (blue5 a b ∧ blue5 b c ∧ blue5 d e) := by unfold distinct5 at h; unfold blue5; omega
theorem lower7_blue (a b c d e : Nat) (h : distinct5 a b c d e)
    (ha : a<6) (hb : b<6) (hc : c<6) (hd : d<6) (he : e<6) :
    ¬ (blue6 a b ∧ blue6 b c ∧ blue6 d e) := by unfold distinct5 at h; unfold blue6; omega
theorem red_copy_no_hub_edge (a b c d e : Nat) (h : distinct5 a b c d e)
    (hr : red6 a b ∧ red6 b c ∧ red6 d e) :
    ¬ (a<2 ∧ b<2) ∧ ¬ (b<2 ∧ c<2) ∧ ¬ (d<2 ∧ e<2) := by
  unfold distinct5 at h; unfold red6 at hr; omega
theorem three_disjoint_impossible {α : Type} [DecidableEq α] (S A B C : Finset α)
    (hs : S.card=8) (ha : A.card=3) (hb : B.card=3) (hc : C.card=3)
    (hA : A⊆S) (hB : B⊆S) (hC : C⊆S)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C) : False := by
  have hU : A∪B∪C ⊆ S := Finset.union_subset (Finset.union_subset hA hB) hC
  have hdis : Disjoint (A∪B) C := Finset.disjoint_union_left.mpr ⟨hac,hbc⟩
  have hcard := Finset.card_le_card hU
  rw [Finset.card_union_of_disjoint hdis,Finset.card_union_of_disjoint hab,ha,hb,hc,hs] at hcard
  omega
theorem source_eight : Fintype.card (Fin 2 × Fin 4)=8 := by decide
#print axioms LeanMathProofs.Range1801_1850.N1801.lower6_red
#print axioms LeanMathProofs.Range1801_1850.N1801.lower6_blue
#print axioms LeanMathProofs.Range1801_1850.N1801.lower7_blue
#print axioms LeanMathProofs.Range1801_1850.N1801.red_copy_no_hub_edge
#print axioms LeanMathProofs.Range1801_1850.N1801.three_disjoint_impossible
#print axioms LeanMathProofs.Range1801_1850.N1801.source_eight
end LeanMathProofs.Range1801_1850.N1801

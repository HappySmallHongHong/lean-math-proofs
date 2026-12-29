import Mathlib.Tactic
/-! Constructions of difference covering arrays, JCTA 104 (2003), 327–339,
https://doi.org/10.1016/j.jcta.2003.09.005.
For each distinct pair of rows all group differences occur among columns.
Additive abelian case, arbitrary finite rows and columns. -/
namespace LeanMathProofs.Range1051_1100.N1057
variable {R C G:Type*} [Fintype C] [Fintype G] [AddCommGroup G]
def Cover (A:R→C→G) : Prop :=
  ∀ i j:R,i≠j→Function.Surjective (fun c=>A i c-A j c)
def Once (A:R→C→G) : Prop :=
  ∀ i j:R,i≠j→Function.Bijective (fun c=>A i c-A j c)
theorem column_bound {A:R→C→G} (h:Cover A) {i j:R} (hne:i≠j) :
    Fintype.card G≤Fintype.card C :=
  Fintype.card_le_of_surjective _ (h i j hne)
theorem equality_iff_once {A:R→C→G} (h:Cover A)
    (he:Fintype.card C=Fintype.card G) : Once A := by
  intro i j ne
  exact (Fintype.bijective_iff_surjective_and_card _).mpr ⟨h i j ne,he⟩
def sample (i:Fin 3) (j:Fin 3) : ZMod 2 :=
  if i=1 ∧ j=1 then 1 else if i=2 ∧ j=2 then 1 else 0
theorem model : Cover sample := by unfold Cover Function.Surjective;decide
theorem repeated : sample 0 0-sample 1 0=sample 0 2-sample 1 2 := by decide
theorem binary_two_columns_impossible : ¬∃ A:Fin 3→Fin 2→ZMod 2,Cover A := by
  intro ⟨A,h⟩
  have H : ∀ (a b c d e f:ZMod 2),
      (a-c=0∨b-d=0)→(a-c=1∨b-d=1)→
      (a-e=0∨b-f=0)→(a-e=1∨b-f=1)→
      (c-e=0∨d-f=0)→(c-e=1∨d-f=1)→False := by decide
  have H' (i j:Fin 3) (hne:i≠j) (z:ZMod 2) :
      A i 0-A j 0=z∨A i 1-A j 1=z := by
    obtain ⟨k,hk⟩:=h i j hne z
    fin_cases k <;> simp_all
  exact H _ _ _ _ _ _ (H' 0 1 (by decide) 0) (H' 0 1 (by decide) 1)
    (H' 0 2 (by decide) 0) (H' 0 2 (by decide) 1)
    (H' 1 2 (by decide) 0) (H' 1 2 (by decide) 1)
#print axioms column_bound
#print axioms equality_iff_once
#print axioms model
#print axioms repeated
#print axioms binary_two_columns_impossible
end LeanMathProofs.Range1051_1100.N1057

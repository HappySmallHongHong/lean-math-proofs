import Mathlib
/-! Beaudou–Quintero DML17 75–80 Lemma1.1. Disconnected metric cross-component pair lines {u,v}, exact cardinality and singleton-case extra line argument. Conditional on source graph distance definition. -/
namespace LeanMathProofs.Range1851_1900.N1858
def line {A B : Type*} [DecidableEq A] [DecidableEq B] (a : A) (b : B) : Finset (A ⊕ B) :=
  {Sum.inl a,Sum.inr b}
theorem injective_lines {A B : Type*} [DecidableEq A] [DecidableEq B] :
    Function.Injective (fun z : A×B => line z.1 z.2) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  change line a b=line c d at h
  have ha : Sum.inl a ∈ line c d := by rw [←h];simp [line]
  have hb : Sum.inr b ∈ line c d := by rw [←h];simp [line]
  simp [line] at ha hb
  simp [ha,hb]
theorem cross_count (a b : ℕ) :
    ((Finset.univ : Finset (Fin a × Fin b)).image (fun z => line z.1 z.2)).card = a*b := by
  rw [Finset.card_image_of_injective _ injective_lines]
  simp
theorem at_least_order (a b : ℕ) (ha : 2≤a) (hb : 2≤b) : a+b≤a*b := by
  nlinarith [Nat.zero_le ((a-2)*(b-2)),Nat.sub_add_cancel ha,Nat.sub_add_cancel hb]
theorem singleton_extra (b : ℕ) (hb : 2≤b) :
    ∃ L : Finset (Fin 1 ⊕ Fin b), L.card=2 ∧
      ∀ z : Fin 1 × Fin b, L ≠ line z.1 z.2 := by
  let v : Fin b := ⟨0,by omega⟩
  let w : Fin b := ⟨1,by omega⟩
  have hn : v≠w := by intro h;have hh:=congrArg Fin.val h; simp [v,w] at hh
  refine ⟨{Sum.inr v,Sum.inr w},by simp [hn],?_⟩
  intro z h
  have hh : Sum.inl z.1 ∈ ({Sum.inr v,Sum.inr w} : Finset (Fin 1 ⊕ Fin b)) := by rw [h];simp [line]
  simp at hh
#print axioms LeanMathProofs.Range1851_1900.N1858.injective_lines
#print axioms LeanMathProofs.Range1851_1900.N1858.cross_count
#print axioms LeanMathProofs.Range1851_1900.N1858.at_least_order
#print axioms LeanMathProofs.Range1851_1900.N1858.singleton_extra
end LeanMathProofs.Range1851_1900.N1858

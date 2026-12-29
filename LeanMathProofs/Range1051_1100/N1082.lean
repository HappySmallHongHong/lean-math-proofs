import Mathlib.Tactic
/-! Chajda, Länger et al., Orthomodular and Skew Orthomodular Posets,
Symmetry 15(4) 810 (2023), Definition 1 and dual form.
https://doi.org/10.3390/sym15040810 -/
namespace LeanMathProofs.Range1051_1100.N1082
variable {P : Type*} [PartialOrder P] [BoundedOrder P]
def GOM (c:P→P) : Prop :=
  ∀ x y:P,x≤y → ∀ z:P,(y≤z ↔ x≤z ∧ ∀ w:P,w≤y→w≤c x→w≤z)
def DualGOM (c:P→P) : Prop :=
  ∀ x y:P,x≤y → ∀ z:P,(z≤x ↔ z≤y ∧ ∀ w:P,x≤w→c y≤w→z≤w)
structure Skew where
  c : P→P
  invol : ∀ x, c (c x)=x
  anti : Antitone c
  lower : ∀ x z, z≤x → z≤c x → z=⊥
  upper : ∀ x z, x≤z → c x≤z → z=⊤
  gom : GOM c
omit [BoundedOrder P] in
theorem order_dual_iff (c:P→P) (h:∀ x,c (c x)=x) (ha:Antitone c) (x y:P) :
    c y≤c x ↔ x≤y := by
  constructor
  · intro H
    have E:=ha H
    simpa only [h] using E
  · intro H; exact ha H
theorem dual_law (S:Skew (P:=P)) : DualGOM S.c := by
  intro x y hxy z
  have H:=S.gom (S.c y) (S.c x) (S.anti hxy) (S.c z)
  constructor
  · intro hz
    obtain ⟨A,B⟩ := H.mp (S.anti hz)
    refine ⟨(order_dual_iff S.c S.invol S.anti z y).mp A,?_⟩
    intro w hx hw
    have H1:=S.anti hx
    have H2:=S.anti hw
    exact (order_dual_iff S.c S.invol S.anti z w).mp (B (S.c w) H1 H2)
  · rintro ⟨hz,HZ⟩
    apply (order_dual_iff S.c S.invol S.anti z x).mp
    apply H.mpr
    refine ⟨S.anti hz,?_⟩
    intro w hw hwy
    have H1:=S.anti hw
    rw [S.invol] at H1
    have H2:=S.anti hwy
    simp only [S.invol] at H2
    have E:=S.anti (HZ (S.c w) H1 H2)
    simpa only [S.invol] using E
theorem cancellation (S:Skew (P:=P)) (x y:P) (hxy:x≤y)
    (h:∀ w:P,w≤y→w≤S.c x→w=⊥) : x=y := by
  apply le_antisymm hxy
  apply (S.gom x y hxy x).mpr
  exact ⟨le_rfl,fun w hw hw' => by rw [h w hw hw'];exact bot_le⟩
-- Four-element Boolean algebra (two independent coordinates) as non-chain model.
def cBool (p:Bool×Bool) : Bool×Bool := (!p.1,!p.2)
def model : Skew (P:=Bool×Bool) where
  c:=cBool
  invol:=by decide
  anti:=by decide
  lower:=by decide
  upper:=by decide
  gom:=by unfold GOM; decide
theorem incomparable : ¬((true,false):Bool×Bool)≤(false,true) ∧
    ¬((false,true):Bool×Bool)≤(true,false) := by decide
#print axioms order_dual_iff
#print axioms dual_law
#print axioms cancellation
#print axioms model
#print axioms incomparable
end LeanMathProofs.Range1051_1100.N1082

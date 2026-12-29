import Mathlib.Order.Lattice
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic
/-!
Ivan Chajda and Helmut Länger, *Weakly Orthomodular and Dually Weakly
Orthomodular Lattices*, Order, DOI 10.1007/s11083-017-9448-x,
Definition 2.1, Lemma 2.4, Corollary 2.5, Example 2.3.
https://d-nb.info/1153429136/34
This is the Chajda/Länger version, not the differently defined WOM law on
ortholattices. Neither bounds nor involution nor antitonicity imposed.
-/
namespace LeanMathProofs.Range0901_0950.N0921

def Weak {L : Type*} [Lattice L] (neg : L→L) : Prop :=
  ∀ x y : L, x≤y → y=x⊔(y⊓neg x)

def DualWeak {L : Type*} [Lattice L] (neg : L→L) : Prop :=
  ∀ x y : L, x≤y → x=y⊓(x⊔neg y)

theorem greatest {L : Type*} [Lattice L] {neg : L→L} (h : Weak neg) (a b : L) :
    a≤b⊔neg b := by
  calc
    a ≤ a⊔b := le_sup_left
    _ = b⊔((a⊔b)⊓neg b) := h b _ le_sup_right
    _ ≤ b⊔neg b := sup_le_sup_left inf_le_right b

theorem least {L : Type*} [Lattice L] {neg : L→L} (h : DualWeak neg) (a b : L) :
    b⊓neg b≤a := by
  calc
    b⊓neg b ≤ b⊓((a⊓b)⊔neg b) := inf_le_inf_left b le_sup_right
    _ = a⊓b := (h _ b inf_le_right).symm
    _ ≤ a := inf_le_left

theorem bounded_complemented {L : Type*} [Lattice L] [Nonempty L]
    (neg : L→L) (h1 : Weak neg) (h2 : DualWeak neg) :
    ∃ bot top : L, (∀ x : L, bot≤x ∧ x≤top ∧ x⊔neg x=top ∧ x⊓neg x=bot) ∧
      neg bot=top ∧ neg top=bot := by
  obtain ⟨a⟩ := ‹Nonempty L›
  let bot := a⊓neg a
  let top := a⊔neg a
  have hlo (x : L) : bot≤x := least h2 x a
  have hhi (x : L) : x≤top := greatest h1 x a
  have hcomp (x : L) : x⊔neg x=top ∧ x⊓neg x=bot :=
    ⟨le_antisymm (hhi _) (greatest h1 top x),le_antisymm (least h2 bot x) (hlo _)⟩
  refine ⟨bot,top,fun x => ⟨hlo x,hhi x,hcomp x⟩,?_⟩
  constructor
  · have he := (hcomp bot).1
    rwa [sup_eq_right.mpr (hlo _)] at he
  · have he := (hcomp top).2
    rwa [inf_eq_right.mpr (hhi _)] at he

/-- The five-element modular diamond with three incomparable atoms. -/
inductive Diamond where
  | bot | a | b | c | top
  deriving DecidableEq, Fintype
open Diamond

def dle (x y : Diamond) : Prop := x=bot ∨ y=top ∨ x=y
instance : DecidableRel dle := by
  intro x y
  unfold dle
  infer_instance
instance : LE Diamond := ⟨dle⟩
instance : DecidableRel (fun x y : Diamond => x≤y) := by
  intro x y
  change Decidable (dle x y)
  unfold dle
  infer_instance

instance : PartialOrder Diamond where
  le := dle
  le_refl := by decide +kernel
  le_trans := by decide +kernel
  le_antisymm := by decide +kernel

def dj (x y : Diamond) : Diamond := if x≤y then y else if y≤x then x else top
def dm (x y : Diamond) : Diamond := if x≤y then x else if y≤x then y else bot

instance : Lattice Diamond where
  sup := dj
  inf := dm
  le_sup_left := by decide +kernel
  le_sup_right := by decide +kernel
  sup_le := by decide +kernel
  inf_le_left := by decide +kernel
  inf_le_right := by decide +kernel
  le_inf := by decide +kernel

def cycleNeg : Diamond→Diamond
  | bot => top
  | top => bot
  | a => b
  | b => c
  | c => a

theorem model : Weak cycleNeg ∧ DualWeak cycleNeg := by
  constructor
  · unfold Weak
    decide +kernel
  · unfold DualWeak
    decide +kernel

theorem model_not_involution : cycleNeg (cycleNeg a)≠a := by decide

#print axioms greatest
#print axioms least
#print axioms bounded_complemented
#print axioms model
#print axioms model_not_involution
end LeanMathProofs.Range0901_0950.N0921

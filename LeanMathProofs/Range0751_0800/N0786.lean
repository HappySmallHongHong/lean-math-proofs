import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Notation
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
namespace LeanMathProofs.Range0751_0800.N0786
/-- Lama, B N, Mazumdar, D'Souza, Extensions of I-Reversible Rings,
https://arxiv.org/abs/2207.07344, reproducing the Khurana–Khurana definition. -/
def IReversible (R : Type*) [Ring R] : Prop :=
  ∀ a b : R, a*b≠0 → (a*b)*(a*b)=a*b → (b*a)*(b*a)=b*a
def Reversible (R : Type*) [Ring R] : Prop :=
  ∀ a b : R, a*b=0 → b*a=0
variable {R S : Type*} [Ring R] [Ring S]
theorem from_reversible (h : Reversible R) : IReversible R := by
  intro a b _hne hab
  have hh : a*(b*a*b-b)=0 := by
    calc
      _=(a*b)*(a*b)-a*b := by noncomm_ring
      _=0 := by rw [hab,sub_self]
  have h' := h a (b*a*b-b) hh
  have hx : (b*a)*(b*a)-b*a=0 := by
    calc
      _=(b*a*b-b)*a := by noncomm_ring
      _=0 := h'
  exact sub_eq_zero.mp hx
theorem iff_all_idempotents :
    Reversible R ↔ (∀ a b : R, (a*b)*(a*b)=a*b → (b*a)*(b*a)=b*a) := by
  constructor
  · intro h a b hab
    by_cases hz : a*b=0
    · rw [h a b hz,zero_mul]
    · exact from_reversible h a b hz hab
  · intro h a b hab
    have hba := h a b (by rw [hab,zero_mul])
    have hz : (b*a)*(b*a)=0 := by
      calc
        _=b*(a*b)*a := by noncomm_ring
        _=0 := by rw [hab,mul_zero,zero_mul]
    exact hba.symm.trans hz
/-- A nontrivial direct product is i-reversible exactly when both factors are ordinarily reversible. -/
theorem product_iff [Nontrivial R] [Nontrivial S] :
    IReversible (R×S) ↔ Reversible R ∧ Reversible S := by
  constructor
  · intro h
    constructor
    · intro a b hab
      let x : R×S := (a,1)
      let y : R×S := (b,1)
      have hxy : x*y=(0,1) := by ext <;> simp [x,y,hab]
      have hne : x*y≠0 := by rw [hxy]; intro hh; have h' := congrArg Prod.snd hh; exact one_ne_zero h'
      have hid : (x*y)*(x*y)=x*y := by rw [hxy]; ext <;> simp
      have hh := h x y hne hid
      have hf : (b*a)*(b*a)=b*a := congrArg Prod.fst hh
      have hz : (b*a)*(b*a)=0 := by calc
        _=b*(a*b)*a := by noncomm_ring
        _=0 := by rw [hab,mul_zero,zero_mul]
      exact hf.symm.trans hz
    · intro a b hab
      let x : R×S := (1,a)
      let y : R×S := (1,b)
      have hxy : x*y=(1,0) := by ext <;> simp [x,y,hab]
      have hne : x*y≠0 := by rw [hxy]; intro hh; have h' := congrArg Prod.fst hh; exact one_ne_zero h'
      have hid : (x*y)*(x*y)=x*y := by rw [hxy]; ext <;> simp
      have hh := h x y hne hid
      have hf : (b*a)*(b*a)=b*a := congrArg Prod.snd hh
      have hz : (b*a)*(b*a)=0 := by calc
        _=b*(a*b)*a := by noncomm_ring
        _=0 := by rw [hab,mul_zero,zero_mul]
      exact hf.symm.trans hz
  · rintro ⟨hR,hS⟩
    apply from_reversible
    intro a b h
    exact Prod.ext (hR a.1 b.1 (congrArg Prod.fst h))
      (hS a.2 b.2 (congrArg Prod.snd h))
abbrev M := Matrix (Fin 2) (Fin 2) (ZMod 2)
set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
theorem model : IReversible M := by
  unfold IReversible
  decide
theorem model_not_reversible : ¬ Reversible M := by
  intro h
  let a : M := !![0,1; 0,0]
  let b : M := !![1,0; 0,0]
  have hab : a*b=0 := by decide
  have hba : b*a≠0 := by decide
  exact hba (h a b hab)
#print axioms from_reversible
#print axioms iff_all_idempotents
#print axioms product_iff
#print axioms model
#print axioms model_not_reversible
end LeanMathProofs.Range0751_0800.N0786

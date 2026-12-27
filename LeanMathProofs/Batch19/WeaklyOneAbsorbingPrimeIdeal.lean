import Mathlib.Tactic
import Mathlib.RingTheory.Ideal.Basic
/-! Koç et al., On Weakly 1-Absorbing Prime Ideals, arXiv:2005.10365,
Definition 1. The three factors are explicitly nonunits. -/
namespace Batch19.WeaklyOneAbsorbingPrimeIdeal
variable {R:Type*} [CommRing R]
def WeakOne (I:Ideal R) : Prop :=
  I≠⊤ ∧ ∀ a b c:R, ¬IsUnit a → ¬IsUnit b → ¬IsUnit c →
    a*b*c≠0 → a*b*c∈I → a*b∈I ∨ c∈I
def OneAbsorbing (I:Ideal R) : Prop :=
  ∀ a b c:R, ¬IsUnit a → ¬IsUnit b → ¬IsUnit c →
    a*b*c∈I → a*b∈I ∨ c∈I
theorem square_witness (I:Ideal R) (h:WeakOne I)
    {a b c:R} (ha:¬IsUnit a) (hb:¬IsUnit b) (hc:¬IsUnit c)
    (hab:a*b∉I) (hci:c∉I) (hprod:a*b*c∈I) : a*b*c=0 := by
  by_contra H
  exact (h.2 _ _ _ ha hb hc H hprod).elim hab hci
-- Multiplicative zero-set preimage under an injective ring map preserves the law
-- when units are reflected as units (as well as sent to units).
theorem comap (S:Type*) [CommRing S] (f:R→+*S) (hf:Function.Injective f)
    (units:∀ x:R,IsUnit (f x)→IsUnit x) (I:Ideal S) (h:WeakOne I) :
    WeakOne (I.comap f) := by
  refine ⟨?_,?_⟩
  · intro H
    have M:(1:R)∈I.comap f:=by rw [H];simp
    have N:(1:S)∈I:=by simpa using M
    exact h.1 (I.eq_top_of_isUnit_mem N isUnit_one)
  · intro a b c ha hb hc ne mem
    have H0:f (a*b*c)≠0:=fun H=>ne (hf (by simpa using H))
    have M:f a*f b*f c∈I:=by simpa only [Ideal.mem_comap,map_mul] using mem
    have G:=h.2 (f a) (f b) (f c) (fun H=>ha (units _ H))
      (fun H=>hb (units _ H)) (fun H=>hc (units _ H))
      (by simpa only [map_mul] using H0) M
    simpa only [Ideal.mem_comap,map_mul] using G
theorem zero_model : WeakOne (⊥:Ideal (ZMod 8)) ∧
    ¬OneAbsorbing (⊥:Ideal (ZMod 8)) := by
  constructor
  · refine ⟨?_,?_⟩
    · intro H
      have M:(1:ZMod 8)∈(⊥:Ideal (ZMod 8)):=by rw [H];simp
      exact (by decide : (1:ZMod 8)≠0) (by simpa using M)
    · intro a b c _ _ _ ne mem
      exact (ne (by simpa using mem)).elim
  · intro H
    have N:¬IsUnit (2:ZMod 8):=by decide
    have E:=H 2 2 2 N N N (by simp;decide)
    rcases E with H|H
    · exact (by simp; decide : (4:ZMod 8)∉(⊥:Ideal (ZMod 8))) H
    · exact (by simp; decide : (2:ZMod 8)∉(⊥:Ideal (ZMod 8))) H
def I8 : Ideal (ZMod 8) := Ideal.span ({4}:Set (ZMod 8))
theorem mem_I8 (x:ZMod 8) : x∈I8 ↔ x=0 ∨ x=4 := by
  rw [I8,Ideal.mem_span_singleton']
  have H:∀ x:ZMod 8,(∃ a:ZMod 8,a*4=x) ↔ x=0∨x=4:=by decide
  exact H x
theorem nonzero_model : WeakOne I8 ∧ OneAbsorbing I8 ∧
    (4:ZMod 8)∈I8 ∧ (4:ZMod 8)≠0 ∧ (2:ZMod 8)∉I8 := by
  have H:OneAbsorbing I8 := by
    intro a b c ha hb hc mem
    simp only [mem_I8] at mem ⊢
    have H:∀ a b c:ZMod 8,¬IsUnit a→¬IsUnit b→¬IsUnit c→
      (a*b*c=0∨a*b*c=4)→(a*b=0∨a*b=4)∨c=0∨c=4 := by decide
    exact H a b c ha hb hc mem
  refine ⟨⟨?_,?_⟩,H,?_,by decide,?_⟩
  · intro E
    have M:(1:ZMod 8)∈I8:=by rw [E];simp
    rw [mem_I8] at M
    exact M.elim (by decide) (by decide)
  · intro a b c ha hb hc _ mem
    exact H a b c ha hb hc mem
  · rw [mem_I8];decide
  · rw [mem_I8];decide
#print axioms nonzero_model
#print axioms square_witness
#print axioms comap
#print axioms zero_model
end Batch19.WeaklyOneAbsorbingPrimeIdeal

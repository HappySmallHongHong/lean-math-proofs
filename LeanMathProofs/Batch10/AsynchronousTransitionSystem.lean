import Lean
/-! Winskel–Nielsen, Models for Concurrency, Chapter 10 (pp91–92),
https://www.cst.cam.ac.uk/~gw104/winskel-nielsen-models-for-concurrency.pdf#page=93 .
Asynchronous transition system: inhabited initial state, every event
occurs, deterministic labels, symmetric irreflexive independence and
both forward/backward diamond. Derive 3-event reversal. -/
namespace Batch10.AsynchronousTransitionSystem
structure ATS (S E : Type) where
  start : S
  step : S→E→S→Prop
  I : E→E→Prop
  irrefl : ∀ e,¬I e e
  sym : ∀ e f,I e f→I f e
  occurs : ∀ e,∃ x y,step x e y
  det : ∀ x e y z,step x e y→step x e z→y=z
  diamond : ∀ x e f y z,I e f→step x e y→step x f z→∃ u,step y f u∧step z e u
  reorder : ∀ x e f y u,I e f→step x e y→step y f u→∃ z,step x f z∧step z e u
variable {S E : Type} (T : ATS S E)
theorem uniqueSquare (x : S) (e f : E) (y z u v : S)
    (h : T.I e f) (hy : T.step x e y) (hz : T.step x f z)
    (hu : T.step y f u) (hv : T.step z e v) : u=v := by
  obtain ⟨w,hw,hw'⟩ := T.diamond x e f y z h hy hz
  exact (T.det _ _ _ _ hu hw).trans (T.det _ _ _ _ hv hw').symm
theorem reverseThree (s s1 s2 u : S) (e f g : E) (hef : T.I e f) (heg : T.I e g) (hfg : T.I f g)
    (h1 : T.step s e s1) (h2 : T.step s1 f s2) (h3 : T.step s2 g u) :
    ∃ z1 z2,T.step s g z1∧T.step z1 f z2∧T.step z2 e u := by
  obtain ⟨v,hv1,hv2⟩:= T.reorder s e f s1 s2 hef h1 h2
  obtain ⟨w,hw1,hw2⟩:= T.reorder v e g s2 u heg hv2 h3
  obtain ⟨z,hz1,hz2⟩:= T.reorder s f g v w hfg hv1 hw1
  exact ⟨z,w,hz1,hz2,hw2⟩
def action (x : Bool×Bool) (e : Bool) : Bool×Bool :=
  if e then (!x.1,x.2) else (x.1,!x.2)
def model : ATS (Bool×Bool) Bool where
  start:=(false,false)
  step:=fun x e y=>action x e=y
  I:=Ne
  irrefl:=by decide
  sym:=by decide
  occurs:=fun e=>⟨(false,false),action (false,false) e,rfl⟩
  det:=fun _ _ _ _ h k=>h.symm.trans k
  diamond:=by
    intro x e f y z hi hy hz
    subst y; subst z
    refine ⟨action (action x e) f,rfl,?_⟩
    cases e <;> cases f <;> simp_all [action]
  reorder:=by
    intro x e f y u hi hy hu
    subst y; subst u
    refine ⟨action x f,rfl,?_⟩
    cases e <;> cases f <;> simp_all [action]
#print axioms uniqueSquare
#print axioms reverseThree
#print axioms model
end Batch10.AsynchronousTransitionSystem

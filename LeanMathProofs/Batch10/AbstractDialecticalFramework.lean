import Lean
/-! Brewka–Woltran, Abstract Dialectical Frameworks (KR2010), acceptance
conditions; operator-based three-valued semantics,
https://iccl.inf.tu-dresden.de/w/images/7/70/HS1092234865_2013_report1.pdf#page=11 .
Use total Boolean valuations with parent-dependence explicit.
Characteristic operator entailed labels by all completions; derive
monotonicity under information ordering. -/
namespace Batch10.AbstractDialecticalFramework
def Info {A : Type} (v w : A→Option Bool) := ∀ a b,v a=some b→w a=some b
def Completion {A : Type} (v : A→Option Bool) (w : A→Bool) :=
  ∀ a b,v a=some b→w a=b
structure ADF (A : Type) where
  parents : A→A→Prop
  accept : A→(A→Bool)→Bool
  locality : ∀ a v w,(∀ x,parents a x→v x=w x)→accept a v=accept a w
variable {A : Type} (D : ADF A)
def Forced (v : A→Option Bool) (a : A) (b : Bool) :=
  ∀ w,Completion v w→D.accept a w=b
theorem completionsReverse (v w : A→Option Bool) (h : Info v w) (u : A→Bool)
    (hu : Completion w u) : Completion v u :=
  fun a b hv=>hu a b (h a b hv)
theorem characteristicMonotone (v w : A→Option Bool) (h : Info v w) (a : A) (b : Bool)
    (hv : Forced D v a b) : Forced D w a b :=
  fun u hu=>hv u (completionsReverse v w h u hu)
theorem hasCompletion (v : A→Option Bool) : ∃ w,Completion v w := by
  refine ⟨fun a=>(v a).getD false,?_⟩
  intro a b h; change (v a).getD false=b; rw [h]; rfl
theorem forcedUnique (v : A→Option Bool) (a : A) (b c : Bool)
    (h : Forced D v a b) (k : Forced D v a c) : b=c := by
  obtain ⟨w,hw⟩:=hasCompletion v
  exact (h w hw).symm.trans (k w hw)
def model : ADF Bool where
  parents:=fun a b=>a≠b
  accept:=fun a v=>if a then v false else !(v true)
  locality:=by
    intro a v w h
    cases a
    · have e:=h true (by decide); simp [e]
    · have e:=h false (by decide); simp [e]
theorem exampleForce : Forced model (fun a=>if a then none else some true) true true := by
  intro w h; exact h false true rfl
#print axioms characteristicMonotone
#print axioms forcedUnique
#print axioms model
#print axioms exampleForce
end Batch10.AbstractDialecticalFramework

import Lean
/-! de Alfaro–Henzinger interface automata, input, output and hidden
labels with disjoint alphabets, https://web.cs.wpi.edu/~heineman/html/teaching_/CS562/p109-de_alfaro.pdf .
Internals-free alternating simulation variant (explicitly no silent
paths). Inputs contravariant; outputs covariant. -/
namespace LeanMathProofs.Range0451_0500.N0486
structure IA (A S : Type) where
  start : S
  input : A→Prop
  output : A→Prop
  disjoint : ∀ a, input a→¬ output a
  step : S→A→S→Prop
  typed : ∀ s a t, step s a t→input a ∨ output a
def Refines {A S T : Type} (M : IA A S) (N : IA A T) (R : S→T→Prop) :=
  R M.start N.start ∧
  (∀ a, M.input a↔N.input a) ∧ (∀ a,M.output a↔N.output a) ∧
  ∀ x y, R x y →
    (∀ a y', N.input a→N.step y a y'→∃ x', M.step x a x' ∧ R x' y') ∧
    (∀ a x', M.output a→M.step x a x'→∃ y', N.step y a y' ∧ R x' y')
theorem compose {A S T U : Type} (M : IA A S) (N : IA A T) (P : IA A U)
    (R : S→T→Prop) (Q : T→U→Prop) (h : Refines M N R) (k : Refines N P Q) :
    Refines M P (fun x z => ∃ y,R x y ∧ Q y z) := by
  refine ⟨⟨N.start,h.1,k.1⟩,fun a=>(h.2.1 a).trans (k.2.1 a),fun a=>(h.2.2.1 a).trans (k.2.2.1 a),?_⟩
  intro x z hr
  obtain ⟨y,hr,hq⟩ := hr
  constructor
  · intro a z' ha hz
    obtain ⟨y',hy,hq'⟩ := (k.2.2.2 y z hq).1 a z' ha hz
    obtain ⟨x',hx,hr'⟩ := (h.2.2.2 x y hr).1 a y' ((k.2.1 a).mpr ha) hy
    exact ⟨x',hx,y',hr',hq'⟩
  · intro a x' ha hx
    obtain ⟨y',hy,hr'⟩ := (h.2.2.2 x y hr).2 a x' ha hx
    obtain ⟨z',hz,hq'⟩ := (k.2.2.2 y z hq).2 a y' ((h.2.2.1 a).mp ha) hy
    exact ⟨z',hz,y',hr',hq'⟩
def model (inputEnabled outputEnabled : Bool) : IA Bool Unit where
  start := ()
  input := fun a=>a=false
  output := fun a=>a=true
  disjoint := by intro a h k; rw [h] at k; contradiction
  step := fun _ a _=>if a then outputEnabled=true else inputEnabled=true
  typed := by intro _ a _ _; cases a <;> simp
theorem exampleRefines : Refines (model true false) (model false true) (fun _ _=>True) := by
  refine ⟨trivial,fun _=>Iff.rfl,fun _=>Iff.rfl,?_⟩
  intro x y _
  constructor
  · intro a y' ha hs; change a=false at ha; subst a; contradiction
  · intro a x' ha hs; change a=true at ha; subst a; contradiction
#print axioms compose
#print axioms model
#print axioms exampleRefines
end LeanMathProofs.Range0451_0500.N0486

import Lean
/-! Cayrol, Cohen, Lagasquie–Schiex, Higher-Order Interactions in Abstract
Argumentation, Definitions 29–30 and deductive support mediated attack
scope (Def38), https://cgi.csc.liv.ac.uk/~tbc/publications/VATJAPL.pdf#page=47 .
Two independent relations; impose local deductive support and attack
conflict-freedom on accepted sets. Derive absence of supported and
mediated conflicts via chaining, not the secondary-attack rule
for different (necessary) support semantics. -/
namespace Batch10.BipolarArgumentationFramework
structure BAF (A : Type) where
  attack : A→A→Prop
  support : A→A→Prop
inductive Path {A : Type} (r : A→A→Prop) : A→A→Prop where
  | nil (a : A) : Path r a a
  | cons {a b c : A}:r a b→Path r b c→Path r a c
variable {A : Type} (B : BAF A)
def coherent (accept : A→Prop) :=
 (∀ a b,B.attack a b→accept a→¬accept b) ∧
 (∀ a b,B.support a b→accept a→accept b)
def supportedAttack (a b : A) := ∃ c,Path B.support a c∧B.attack c b
def mediatedAttack (a b : A) := ∃ c,Path B.support b c∧B.attack a c
theorem supportClosure (accept : A→Prop) (h : coherent B accept) (a b : A) (p : Path B.support a b)
    (ha : accept a) : accept b := by
  induction p with
  | nil => exact ha
  | cons e p ih => exact ih (h.2 _ _ e ha)
theorem supportedConflict (accept : A→Prop) (h : coherent B accept) (a b : A)
    (hs : supportedAttack B a b) (ha : accept a) : ¬accept b := by
  obtain ⟨c,hc,hat⟩:=hs
  exact h.1 c b hat (supportClosure B accept h a c hc ha)
theorem mediatedConflict (accept : A→Prop) (h : coherent B accept) (a b : A)
    (hs : mediatedAttack B a b) (ha : accept a) : ¬accept b := by
  obtain ⟨c,hc,hat⟩:=hs
  intro hb
  exact h.1 a c hat ha (supportClosure B accept h b c hc hb)
def model : BAF (Fin 3) where
  attack:=fun a b=>a=1∧b=2
  support:=fun a b=>a=0∧b=1
theorem supportedWitness : supportedAttack model 0 2 :=
  ⟨1,Path.cons (by exact ⟨rfl,rfl⟩) (Path.nil 1),by exact ⟨rfl,rfl⟩⟩
theorem exampleCoherent : coherent model (fun a=>a≠2) := by
  constructor
  · intro a b h ha hb; exact hb h.2
  · intro a b h ha hb; rw [h.2] at hb; contradiction
#print axioms supportClosure
#print axioms supportedConflict
#print axioms mediatedConflict
#print axioms supportedWitness
#print axioms exampleCoherent
end Batch10.BipolarArgumentationFramework

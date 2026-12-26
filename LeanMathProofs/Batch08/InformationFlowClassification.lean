import Lean
/-! Barwise and Seligman's information-flow classifications and infomorphisms,
Goguen, Information Integration in Institutions, section 3.1,
https://cseweb.ucsd.edu/~goguen/pps/ifi04.pdf#page=15 .
Token/type satisfaction with the contravariant satisfaction equation.
Valid sequents transfer in the forward type direction, and infomorphisms
compose with token map reversed.
-/
namespace Batch08.InformationFlowClassification
structure Classification where
  Tok : Type
  Ty : Type
  sat : Tok→Ty→Prop

structure Info (A B : Classification) where
  typ : A.Ty→B.Ty
  tok : B.Tok→A.Tok
  law : ∀ b a, A.sat (tok b) a ↔ B.sat b (typ a)

def Valid (A : Classification) (left right : A.Ty→Prop) :=
  ∀ t, (∀ a, left a→A.sat t a) → ∃ a, right a∧A.sat t a

theorem transfer {A B : Classification} (f : Info A B) (L R : A.Ty→Prop)
    (h : Valid A L R) :
    Valid B (fun b => ∃ a, L a∧f.typ a=b) (fun b => ∃ a, R a∧f.typ a=b) := by
  intro t ht
  have hleft : ∀ a,L a→A.sat (f.tok t) a := by
    intro a ha
    exact (f.law t a).mpr (ht _ ⟨a,ha,rfl⟩)
  obtain ⟨a,ha,hs⟩ := h (f.tok t) hleft
  exact ⟨f.typ a,⟨a,ha,rfl⟩,(f.law t a).mp hs⟩

def compose {A B C : Classification} (f : Info A B) (g : Info B C) : Info A C where
  typ := g.typ ∘ f.typ
  tok := f.tok ∘ g.tok
  law := fun t a => (f.law (g.tok t) a).trans (g.law t (f.typ a))

def model : Classification where
  Tok := Bool
  Ty := Bool
  sat := Eq

def flipInfo : Info model model where
  typ := Bool.not
  tok := Bool.not
  law := by intro t a; change (Bool.not t = a ↔ t = Bool.not a); cases t <;> cases a <;> simp

theorem flipTwice : ∀ a : Bool, (compose flipInfo flipInfo).typ a=a := by intro a; change Bool.not (Bool.not a)=a; cases a <;> rfl

#print axioms transfer
#print axioms compose
#print axioms model
#print axioms flipInfo
#print axioms flipTwice
end Batch08.InformationFlowClassification

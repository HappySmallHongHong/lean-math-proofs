import Mathlib.Data.Set.Basic
import Mathlib.Order.Basic
/-! Christensen and Crane, Causal Sites as Quantum Geometry,
arXiv gr-qc/0410104v2 (2005-09-28), Def2.2, 2.4, 2.5,
https://arxiv.org/pdf/gr-qc/0410104v2#page=4 .
Region partial order with unions, chronology on nonempty regions, cutting
and completion. Axiom 9 repair: nonempty intermediate D, as needed by
Example2.8 (all subsets of any poset). This repair is verified for all
powerset models; not a claim about all other examples. -/
namespace LeanMathProofs.Range0451_0500.N0457
open Set
def path {R : Type} (pre : R→R→Prop) (empty : R) (A C : R) (l : List R) :=
  (∀ x∈l,x≠empty ∧ pre A x ∧ pre x C) ∧
  l.Pairwise pre
def refinement {R : Type} (sub : R→R→Prop) (l m : List R) :=
  ∀ x∈l,∃ y∈m,sub y x
def complete {R : Type} (sub pre : R→R→Prop) (empty A B C : R) :=
  pre A B ∧ pre B C ∧
  ∀ l,path pre empty A C l→∃ m,path pre empty A C m∧refinement sub l m∧∃ y∈m,sub y B
structure CS (R : Type) [SemilatticeSup R] [OrderBot R] where
  pre : R→R→Prop
  trans : ∀ a b c,a≠⊥→b≠⊥→c≠⊥→pre a b→pre b c→pre a c
  irrefl : ∀ a,a≠⊥→¬pre a a
  left : ∀ a b c,a≤b→pre b c→pre a c
  right : ∀ a b c,a≤b→pre c b→pre c a
  sup : ∀ a b c,pre a c→pre b c→pre (a⊔b) c
  cut : R→R→R
  cutPre : ∀ a b,pre (cut a b) a
  cutSub : ∀ a b,cut a b≤b
  greatest : ∀ a b d,pre d a→d≤b→d≤cut a b
  completion : ∀ a c,a≠⊥→c≠⊥→pre a c→
    (∃ d,d≠⊥∧pre a d∧pre d c)→∃ b,complete (·≤·) pre ⊥ a b c
  -- The explicit endpoint condition in path follows from trans and nonemptiness for chains.
variable {R : Type} [SemilatticeSup R] [OrderBot R] (S : CS R)
theorem cutFixed (a b : R) : S.cut a b=b ↔ S.pre b a := by
  constructor
  · intro h; rw [← h]; exact S.cutPre a b
  · intro h; exact le_antisymm (S.cutSub a b) (S.greatest a b b h le_rfl)
theorem cutMono (a b c : R) (h : b≤c) : S.cut a b≤S.cut a c :=
  S.greatest a c _ (S.cutPre a b) ((S.cutSub a b).trans h)
def before {X : Type} [PartialOrder X] (a b : Set X) :=
  ∀ x∈a,∀ y∈b,x<y
def interval {X : Type} [PartialOrder X] (a c : Set X) : Set X :=
  {z | (∀ x∈a,x<z) ∧ (∀ y∈c,z<y)}
noncomputable def model (X : Type) [PartialOrder X] : CS (Set X) where
  pre:=before
  trans:=by
    intro a b c ha hb hc hab hbc x hx z hz
    obtain ⟨y,hy⟩ := Set.nonempty_iff_ne_empty.mpr hb
    exact lt_trans (hab x hx y hy) (hbc y hy z hz)
  irrefl:=by
    intro a h ha; obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr h
    exact lt_irrefl _ (ha x hx x hx)
  left:=fun a b c hab hbc x hx y hy=>hbc x (hab hx) y hy
  right:=fun a b c hab hcb x hx y hy=>hcb x hx y (hab hy)
  sup:=by intro a b c hab hbc x hx y hy; rcases hx with hx|hx; exact hab x hx y hy; exact hbc x hx y hy
  cut:=fun a b=>{x | x∈b∧∀ y∈a,x<y}
  cutPre:=fun a b x hx y hy=>hx.2 y hy
  cutSub:=fun a b x hx=>hx.1
  greatest:=fun a b d h hd x hx=>⟨hd hx,h x hx⟩
  completion:=by
    intro a c ha hc hac h
    obtain ⟨d,hd,had,hdc⟩:=h
    refine ⟨interval a c,?_,?_,?_⟩
    · exact fun x hx z hz=>hz.1 x hx
    · exact fun z hz y hy=>hz.2 y hy
    · intro l hl
      cases l with
      | nil =>
        refine ⟨[d],?_,?_,?_⟩
        · constructor
          · intro x hx; simp at hx; subst x; exact ⟨hd,had,hdc⟩
          · simp
        · simp [refinement]
        · exact ⟨d,by simp,fun z hz=>⟨fun x hx=>had x hx z hz,fun y hy=>hdc z hz y hy⟩⟩
      | cons x xs =>
        refine ⟨x::xs,hl,?_,?_⟩
        · exact fun y hy=>⟨y,hy,le_rfl⟩
        · have hx:=hl.1 x (by simp)
          exact ⟨x,by simp,fun z hz=>⟨fun w hw=>hx.2.1 w hw z hz,fun w hw=>hx.2.2 z hz w hw⟩⟩
-- Literal Axiom 9 trigger allows empty D on the two-element chain.
def A : Set Bool := {false}
def C : Set Bool := {true}
theorem literalTrigger : before A C ∧ before A (∅ : Set Bool) ∧ before (∅ : Set Bool) C := by
  constructor
  · intro x hx y hy; have ex : x=false := hx; have ey : y=true := hy; subst x; subst y; decide
  · exact ⟨fun _ _ _ hy=>False.elim hy,fun _ hx _ _=>False.elim hx⟩
theorem noNonemptyMiddle (d : Set Bool) (hd : d≠∅) (h1 : before A d) (h2 : before d C) : False := by
  obtain ⟨x,hx⟩ := Set.nonempty_iff_ne_empty.mpr hd
  have a:=h1 false (by rfl) x hx
  have b:=h2 x hx true (by rfl)
  cases x <;> contradiction
theorem noLiteralCompletion : ¬∃ b,complete (·⊆·) before (∅ : Set Bool) A b C := by
  rintro ⟨b,hb1,hb2,hb⟩
  have hp : path before (∅ : Set Bool) A C [] := by simp [path]
  obtain ⟨m,hm,_,y,hy,_⟩:=hb [] hp
  exact noNonemptyMiddle y (hm.1 y hy).1 (hm.1 y hy).2.1 (hm.1 y hy).2.2
#print axioms cutFixed
#print axioms cutMono
#print axioms model
#print axioms literalTrigger
#print axioms noLiteralCompletion
end LeanMathProofs.Range0451_0500.N0457

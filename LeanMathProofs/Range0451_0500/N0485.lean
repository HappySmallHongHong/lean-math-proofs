import Lean
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
/-! Projective Hjelmslev planes, PH1–3,
https://www.cambridge.org/core/services/aop-cambridge-core/content/view/D2A5DDD33E80D4EE9E1190337BACB63C/S0008439500063700a.pdf/dual_numbers_and_topological_hjelmslev_planes.pdf#page=3 .
Ordinary projective plane image explicit; incidence quotient distinct
from near-polygon or partial geometry. Model Fano plane. -/
namespace LeanMathProofs.Range0451_0500.N0485
def pn {P L : Type} (inc : P→L→Prop) (x y : P) :=
  ∃ l m, l≠m ∧ inc x l ∧ inc y l ∧ inc x m ∧ inc y m
def ln {P L : Type} (inc : P→L→Prop) (l m : L) :=
  ∃ x y, x≠y ∧ inc x l ∧ inc x m ∧ inc y l ∧ inc y m
structure PP (P L : Type) where
  inc : P→L→Prop
  join : ∀ x y : P, x≠y→∃ l,inc x l∧inc y l
  joinUnique : ∀ x y l m,x≠y→inc x l→inc y l→inc x m→inc y m→l=m
  meet : ∀ l m : L,l≠m→∃ x,inc x l∧inc x m
  meetUnique : ∀ l m x y,l≠m→inc x l→inc x m→inc y l→inc y m→x=y
  quadrangle : ∃ a b c d, a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d ∧
    ∀ l, ¬ (inc a l∧inc b l∧inc c l) ∧ ¬ (inc a l∧inc b l∧inc d l) ∧
          ¬ (inc a l∧inc c l∧inc d l) ∧ ¬ (inc b l∧inc c l∧inc d l)
structure PH (P L P' L' : Type) where
  inc : P→L→Prop
  image : PP P' L'
  p : P→P'
  l : L→L'
  surjP : ∀ x,∃ y,p y=x
  surjL : ∀ x,∃ y,l y=x
  join : ∀ x y,∃ m,inc x m∧inc y m
  meet : ∀ l m,∃ x,inc x l∧inc x m
  epimorphism : ∀ x m,inc x m→image.inc (p x) (l m)
  liftInc : ∀ x m,image.inc x m→∃ a b,p a=x∧l b=m∧inc a b
  pnFibres : ∀ x y,p x=p y↔pn inc x y
  lnFibres : ∀ m n,l m=l n↔ln inc m n
variable {P L P' L' : Type} (H : PH P L P' L')
theorem neighbourTrans (x y z : P) (h : pn H.inc x y) (k : pn H.inc y z) : pn H.inc x z :=
  (H.pnFibres x z).mp ((H.pnFibres x y).mpr h |>.trans ((H.pnFibres y z).mpr k))
theorem uniqueNonneighbourJoin (x y : P) (h : ¬pn H.inc x y) :
    ∃ m,H.inc x m∧H.inc y m∧∀ n,H.inc x n→H.inc y n→n=m := by
  obtain ⟨m,hx,hy⟩ := H.join x y
  refine ⟨m,hx,hy,?_⟩
  intro n hn hk
  by_cases he : n=m
  · exact he
  · exfalso
    exact h ⟨n,m,he,hn,hk,hx,hy⟩
abbrev fano (x l : Fin 7) := (x.val+7-l.val)%7=0 ∨ (x.val+7-l.val)%7=1 ∨ (x.val+7-l.val)%7=3
def plane : PP (Fin 7) (Fin 7) where
  inc := fano
  join := by decide
  joinUnique := by decide
  meet := by decide
  meetUnique := by decide
  quadrangle := by refine ⟨0,1,2,5,?_⟩; decide
def model : PH (Fin 7) (Fin 7) (Fin 7) (Fin 7) where
  inc:=fano
  image:=plane
  p:=id
  l:=id
  surjP:=by intro x; exact ⟨x,rfl⟩
  surjL:=by intro x; exact ⟨x,rfl⟩
  join:=by decide
  meet:=by decide
  epimorphism:=by intros; assumption
  liftInc:=by intro x m h; exact ⟨x,m,rfl,rfl,h⟩
  pnFibres:=by change ∀ x y : Fin 7,x=y↔pn fano x y; unfold pn; decide
  lnFibres:=by change ∀ x y : Fin 7,x=y↔ln fano x y; unfold ln; decide
#print axioms neighbourTrans
#print axioms uniqueNonneighbourJoin
#print axioms model
end LeanMathProofs.Range0451_0500.N0485

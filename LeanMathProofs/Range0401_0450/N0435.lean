import Lean
/-! Ésik and Weil, preclones, rank-sorted operations and ordered slot
substitution, https://orbilu.uni.lu/bitstream/10993/3243/1/Preclones.pdf#page=2 .
Encode disjoint ranked sorts with a rank map; totalized substitution is
constrained only for valid slot lists. Derive interaction of unary
composition with arbitrary substitution.
-/
namespace LeanMathProofs.Range0401_0450.N0435
def rankSum {A : Type} (rank : A→Nat) : List A→Nat
  | [] => 0
  | x::xs => rank x+rankSum rank xs

inductive ZipRel {A B : Type} (r : A→B→Prop) : List A→List B→Prop where
  | nil : ZipRel r [] []
  | cons {a b as bs} : r a b → ZipRel r as bs → ZipRel r (a::as) (b::bs)

structure PC (A : Type) where
  rank : A→Nat
  one : A
  unitRank : rank one=1
  comp : A→List A→A
  rankLaw : ∀ f gs, gs.length=rank f → rank (comp f gs)=rankSum rank gs
  leftUnit : ∀ x, comp one [x]=x
  rightUnit : ∀ f, comp f (List.replicate (rank f) one)=f
  assoc : ∀ f gs hss, gs.length=rank f →
    ZipRel (fun g hs => hs.length=rank g) gs hss →
    comp (comp f gs) hss.flatten=comp f (List.zipWith comp gs hss)

variable {A : Type} (P : PC A)
theorem unaryComposition (x y z : A) (hx : P.rank x=1) (hy : P.rank y=1) :
    P.comp (P.comp x [y]) [z]=P.comp x [P.comp y [z]] := by
  have h := P.assoc x [y] [[z]] (by simp [hx]) (by
    apply ZipRel.cons
    · simp [hy]
    · exact ZipRel.nil)
  exact h

theorem unarySubstitution (x y : A) (gs : List A) (hx : P.rank x=1) (hg : gs.length=P.rank y) :
    P.comp (P.comp x [y]) gs=P.comp x [P.comp y gs] := by
  have h := P.assoc x [y] [gs] (by simp [hx]) (ZipRel.cons hg ZipRel.nil)
  simpa using h

theorem sumAppend (l m : List Nat) :
    rankSum id (l++m)=rankSum id l+rankSum id m := by
  induction l with
  | nil => simp [rankSum]
  | cons a l ih => simp [rankSum,ih,Nat.add_assoc]

theorem sumFlattenZip (gs : List Nat) (hss : List (List Nat))
    (h : ZipRel (fun g hs => hs.length=g) gs hss) :
    rankSum id hss.flatten=rankSum id (List.zipWith (fun _ hs => rankSum id hs) gs hss) := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [List.flatten_cons,List.zipWith,rankSum,sumAppend,ih]

def model : PC Nat where
  rank := id
  one := 1
  unitRank := rfl
  comp := fun _ gs => rankSum id gs
  rankLaw := by intros; rfl
  leftUnit := by intro x; simp [rankSum]
  rightUnit := by
    intro f
    induction f with
    | zero => rfl
    | succ f ih =>
      change rankSum id (List.replicate f 1)=f at ih
      simp [List.replicate_succ,rankSum,ih,Nat.add_comm]
  assoc := by intro f gs hss _ h; exact sumFlattenZip gs hss h

#print axioms unaryComposition
#print axioms unarySubstitution
#print axioms model
end LeanMathProofs.Range0401_0450.N0435

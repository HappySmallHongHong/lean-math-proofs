import Mathlib.Data.List.Sort
import Mathlib.Tactic.NormNum
/-! Quesada, Axiomatics for the Hirsch index and the Egghe index,
Journal of Informetrics5 (2011) 476–480, author manuscript
https://gandalf.fee.urv.cat/professors/AntonioQuesada/168.5.pdf .
PDF pp5,8–9: U', S, AM, SM; Proposition3.7. We isolate restrictions to
already-sorted outputs: these restrictions must follow from the printed
axioms. Zero-citation publications are explicitly valid, and addition pads
the shorter vector by zeros to the longer length. A finite contradiction
shows no index satisfies the four printed axioms simultaneously.
This concerns the inspected author manuscript; no official erratum claim.
-/
namespace LeanMathProofs.Corrections.C0044

def Sorted (x : List ℕ) : Prop := x.Pairwise (·≥·)
instance (x : List ℕ) : Decidable (Sorted x) := by unfold Sorted; infer_instance
def paddedAdd : List ℕ→List ℕ→List ℕ
  | [], y => y
  | x, [] => x
  | a::x,b::y => (a+b)::paddedAdd x y

def UPrime (f : List ℕ→ℕ) : Prop :=
  ∀ x, Sorted x →
    (x.length=1 ∧ 0<x.headD 0 ∨ 2≤x.length ∧ (x.take 2).sum≤3) → f x≤1

def Strong (f : List ℕ→ℕ) : Prop :=
  ∀ x y, Sorted x→Sorted y→x.length<y.length→
    (x=[] ∧ 0<y.headD 0 ∨ x≠[] ∧ x.headD 0<y.getLastD 0) → f x<f y

def Aggregate (f : List ℕ→ℕ) : Prop :=
  ∀ x y, Sorted x→Sorted y→x.length≤y.length→
    (∀ k, k≤y.length→(x.take k).sum≤(y.take k).sum) → f x≤f y

def Subadditive (f : List ℕ→ℕ) : Prop :=
  ∀ x y, Sorted x→Sorted y→Sorted (paddedAdd x y)→x≠[]→y≠[]→
    f (paddedAdd x y)≤f x+f y

theorem inconsistent (f : List ℕ→ℕ)
    (hu : UPrime f) (hs : Strong f) (ha : Aggregate f) (hb : Subadditive f) : False := by
  have h1 := hu [4] (by decide) (by decide)
  have hz := hs [0,0] [1,1,1] (by decide) (by decide) (by decide) (by decide)
  have h2 := hu [1,1,1] (by decide) (by decide)
  have h3 := hs [] [1] (by decide) (by decide) (by decide) (by decide)
  have h4 := hs [1] [2,2] (by decide) (by decide) (by decide) (by decide)
  have h5 := ha [2,2] [4,0] (by decide) (by decide) (by decide) (by
    intro k hk
    have h : k=0 ∨ k=1 ∨ k=2 := by simp at hk; omega
    rcases h with rfl|rfl|rfl <;> decide)
  have h6 := hb [4] [0,0] (by decide) (by decide) (by decide) (by decide) (by decide)
  change f [4,0] ≤ f [4]+f [0,0] at h6
  omega

def egghe (x : List ℕ) : ℕ :=
  ((List.range (x.length+1)).filter (fun k=>k*k≤(x.take k).sum)).foldl max 0

theorem gViolatesSubadditivity :
    egghe [4]=1 ∧ egghe [0,0]=0 ∧ egghe (paddedAdd [4] [0,0])=2 ∧ ¬Subadditive egghe := by
  refine ⟨by decide,by decide,by decide,?_⟩
  intro h
  have hh := h [4] [0,0] (by decide) (by decide) (by decide) (by decide) (by decide)
  change 2≤1+0 at hh
  omega

theorem topCitationClaimFalse :
    egghe [4,0]=2 ∧ ([4,0]:List ℕ)[1]! < egghe [4,0] := by decide

#print axioms inconsistent
#print axioms gViolatesSubadditivity
#print axioms topCitationClaimFalse
end LeanMathProofs.Corrections.C0044

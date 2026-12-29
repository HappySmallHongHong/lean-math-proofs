import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

namespace LeanMathProofs.Range0551_0600.N0583

abbrev Cell := ℕ×ℕ×ℕ

def edge (n : ℕ) : Finset ℕ := {0,n+1}
def inner (n : ℕ) : Finset ℕ := Finset.Icc 1 n
def aboveBottom (n : ℕ) : Finset ℕ := Finset.Icc 1 (n+1)

def redCount (n : ℕ) (p : Cell) : ℕ :=
  (if p.1∈edge n then 1 else 0)+(if p.2.1∈edge n then 1 else 0)+
    (if p.2.2=0 then 1 else 0)

def redTwo (n : ℕ) : Finset Cell :=
  (edge n ×ˢ (edge n ×ˢ aboveBottom n)) ∪
  ((edge n ×ˢ (inner n ×ˢ {0})) ∪ (inner n ×ˢ (edge n ×ˢ {0})))

def redZero (n : ℕ) : Finset Cell :=
  inner n ×ˢ (inner n ×ˢ aboveBottom n)

theorem two_membership (n x y z : ℕ) :
    (x,y,z)∈redTwo n ↔ x≤n+1 ∧ y≤n+1 ∧ z≤n+1 ∧ redCount n (x,y,z)=2 := by
  simp [redTwo,redCount,edge,inner,aboveBottom,Finset.mem_product]
  split_ifs <;> omega

theorem zero_membership (n x y z : ℕ) :
    (x,y,z)∈redZero n ↔ x≤n+1 ∧ y≤n+1 ∧ z≤n+1 ∧ redCount n (x,y,z)=0 := by
  simp [redZero,redCount,edge,inner,aboveBottom,Finset.mem_product]
  omega

theorem counts (n : ℕ) : (redTwo n).card=8*n+4 ∧ (redZero n).card=n*n*(n+1) := by
  have hd1 : Disjoint (edge n ×ˢ (inner n ×ˢ ({0}:Finset ℕ)))
      (inner n ×ˢ (edge n ×ˢ ({0}:Finset ℕ))) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨x,y,z⟩ h1 h2
    simp [edge,inner,Finset.mem_product] at h1 h2
    omega
  have hd2 : Disjoint (edge n ×ˢ (edge n ×ˢ aboveBottom n))
      ((edge n ×ˢ (inner n ×ˢ ({0}:Finset ℕ))) ∪ (inner n ×ˢ (edge n ×ˢ ({0}:Finset ℕ)))) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨x,y,z⟩ h1 h2
    simp [edge,inner,aboveBottom,Finset.mem_product] at h1 h2
    omega
  have hE : (edge n).card=2 := by simp [edge]
  have hI : (inner n).card=n := by simp [inner,Nat.card_Icc]
  have hA : (aboveBottom n).card=n+1 := by simp [aboveBottom,Nat.card_Icc]
  constructor
  · rw [redTwo,Finset.card_union_of_disjoint hd2,Finset.card_union_of_disjoint hd1]
    simp [Finset.card_product,hE,hI,hA]
    omega
  · simp [redZero,Finset.card_product,hI,hA,mul_assoc]

theorem result (n : ℕ) (h : (redTwo n).card=52) :
    n+2=8 ∧ (redZero n).card=252 := by
  rw [(counts n).1] at h
  have hn : n=6 := by omega
  subst n
  rw [(counts 6).2]
  decide

#print axioms two_membership
#print axioms zero_membership
#print axioms counts
#print axioms result
end LeanMathProofs.Range0551_0600.N0583

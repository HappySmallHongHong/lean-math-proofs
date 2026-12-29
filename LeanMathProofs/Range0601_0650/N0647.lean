import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

namespace LeanMathProofs.Range0601_0650.N0647

-- The complete explicit set of nonnegative multiplicities of weight sixty.
def candidates : List (ℕ×ℕ×ℕ) := [(0,0,12),(0,5,8),(0,10,4),(0,15,0),(1,3,9),(1,8,5),(1,13,1),(2,1,10),(2,6,6),(2,11,2),(3,4,7),(3,9,3),(4,2,8),(4,7,4),(4,12,0),(5,0,9),(5,5,5),(5,10,1),(6,3,6),(6,8,2),(7,1,7),(7,6,3),(8,4,4),(8,9,0),(9,2,5),(9,7,1),(10,0,6),(10,5,2),(11,3,3),(12,1,4),(12,6,0),(13,4,1),(14,2,2),(15,0,3),(16,3,0),(17,1,1),(20,0,0)]

def weight (p : ℕ×ℕ×ℕ) : ℕ := 3*p.1+4*p.2.1+5*p.2.2

theorem weights_verified : candidates.all (fun p => weight p == 60)=true := by decide +kernel

def fits (a b c : ℕ) (p : ℕ×ℕ×ℕ) : Bool :=
  decide (p.1≤a ∧ p.2.1≤b ∧ p.2.2≤c)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem bounded_coverage :
    ∀ a : Fin 41, ∀ b : Fin 31,
    3*a.val+4*b.val+5*((120-3*a.val-4*b.val)/5)=120 →
    candidates.any (fits a.val b.val ((120-3*a.val-4*b.val)/5))=true := by decide +kernel

theorem subcollection (a b c : ℕ) (h : 3*a+4*b+5*c=120) :
    ∃ x y z : ℕ, x≤a ∧ y≤b ∧ z≤c ∧ 3*x+4*y+5*z=60 := by
  have hc : (120-3*a-4*b)/5=c := by omega
  have hcov := bounded_coverage ⟨a,by omega⟩ ⟨b,by omega⟩
  have hyes : candidates.any (fits a b c)=true := by
    simpa only [hc] using hcov (by simpa only [hc] using h)
  obtain ⟨p,hmem,hfit⟩ := List.any_eq_true.mp hyes
  have hw := List.all_eq_true.mp weights_verified p hmem
  simp [fits] at hfit
  simp [weight] at hw
  exact ⟨p.1,p.2.1,p.2.2,hfit.1,hfit.2.1,hfit.2.2,hw⟩

#print axioms weights_verified
#print axioms subcollection
end LeanMathProofs.Range0601_0650.N0647

import Mathlib.Data.Finset.Prod
import Mathlib.Tactic
open Finset
namespace LeanMathProofs.Range0501_0550.N0514
-- a,b,c count 1000-,100-,10-value coins; the count of 1 coins is uniquely
-- 1997-(1000*a+100*b+10*c) whenever the latter aggregate is at most 1997.
def payments : Finset (ℕ×ℕ×ℕ) :=
  ((range 2) ×ˢ ((range 20) ×ˢ (range 200))).filter
    (fun p => 1000*p.1+100*p.2.1+10*p.2.2≤1997)
theorem mem_iff (a b c : ℕ) :
    (a,b,c)∈payments ↔ ∃! d : ℕ,1000*a+100*b+10*c+d=1997 := by
  simp only [payments,mem_filter,mem_product,mem_range]
  constructor
  · rintro ⟨_,hh⟩
    refine ⟨1997-(1000*a+100*b+10*c),by omega,?_⟩
    intro d hd; omega
  · rintro ⟨d,hd,_⟩
    exact ⟨⟨by omega,by omega,by omega⟩,by omega⟩
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
theorem solution : payments.card=2650 := by decide
#print axioms mem_iff
#print axioms solution
end LeanMathProofs.Range0501_0550.N0514

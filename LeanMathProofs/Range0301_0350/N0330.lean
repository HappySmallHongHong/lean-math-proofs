import Mathlib.Data.Finset.Card
import Mathlib.Tactic
open Finset
namespace LeanMathProofs.Range0301_0350.N0330
-- d=0 is 1 Jan 2015; day 730 is 31 Dec 2016 (2016 leap).
-- one book per day and new shelf every fourteen days, on day 0,14,...
def books (d : ℕ) := d+1
def shelves (d : ℕ) := d/14+1
def lucky : Finset ℕ := (range 731).filter (fun d=>shelves d∣books d)
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
theorem solution : lucky.card=89 := by decide
#print axioms solution
end LeanMathProofs.Range0301_0350.N0330

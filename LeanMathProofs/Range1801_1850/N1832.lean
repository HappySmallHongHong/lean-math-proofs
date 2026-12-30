import Mathlib.Tactic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Digits
import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Defs

set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
/-! Official HMMT 2024-feb-gutsQ13.
    Primary https://hmmt-archive.s3.amazonaws.com/tournaments/2024/feb/guts/problems.pdf#page=2
    Official solution https://hmmt-archive.s3.amazonaws.com/tournaments/2024/feb/guts/solutions.pdf#page=5
    Original mathematical formalization. -/
namespace LeanMathProofs.Range1801_1850.N1832
open BigOperators

theorem unseen (s:Finset (Fin 6)) (curr:Fin 6) (h:curr∈s) : ((Finset.univ.erase curr)\s).card=6-s.card := by
  have eq : (Finset.univ.erase curr)\s=Finset.univ\s := by ext i; simp; intro hi; exact fun e=>hi (e ▸ h)
  rw [eq,Finset.card_sdiff (Finset.subset_univ _)]; simp
theorem waiting (k:ℕ) (_hk:1≤k) (hK:k≤5) (E:ℚ) (h:E=1+(1-((6:ℚ)-k)/5)*E) : E=5/((6:ℚ)-k) := by
  have hh:(k:ℚ)≤5:=by exact_mod_cast hK
  have hne:((6:ℚ)-k)≠0:=by linarith
  apply (eq_div_iff hne).2
  linarith [show E*(6-(k:ℚ))=5 by linear_combination 5*h]
theorem answer : (1:ℚ)+5/5+5/4+5/3+5/2+5/1=149/12 := by norm_num
#print axioms unseen
#print axioms waiting
#print axioms answer

end LeanMathProofs.Range1801_1850.N1832

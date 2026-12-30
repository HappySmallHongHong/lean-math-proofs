import Mathlib
namespace LeanMathProofs.Range1701_1750.N1744
/- Manes and Tasoulas JCMCC131 (2026), Proposition2.3 proof Eq3. Exact source ternary-word odd-p bijection Q0. -/
inductive L where | u | d | p deriving DecidableEq, Fintype
def pcount : List L→ℕ
| [] => 0
| a::as => (if a=.p then 1 else 0)+pcount as
def lead (as:List L) : L := if pcount as %2 = 0 then .p else .u
def complete (as:List L) := lead as::as
def good : List L→Prop
| [] => False
| a::as => (a=.u ∨ a=.p) ∧ pcount (a::as)%2=1
theorem complete_good (as:List L) : good (complete as) := by
  unfold complete lead
  by_cases h:pcount as%2=0 <;> simp [h,good,pcount] <;> omega
theorem recover (w:List L) (hw:good w) : complete w.tail=w := by
  cases w with
  | nil => simp [good] at hw
  | cons a as =>
    have h: (a=.u ∨ a=.p) ∧ pcount (a::as)%2=1 := hw
    rcases h.1 with h'|h' <;> subst a <;>
      simp [complete,lead,pcount] at * <;> omega
theorem complete_injective : Function.Injective complete := by
  intro a b h
  exact congrArg List.tail h
theorem complete_length (w:List L) : (complete w).length=w.length+1 := rfl
theorem parity_example : complete [.u,.d,.p]=[.u,.u,.d,.p] := by decide
theorem tails_cardinality (n:ℕ) : Fintype.card (Fin n→L)=3^n := by
  rw [Fintype.card_fun, Fintype.card_fin]
  rfl
#print axioms tails_cardinality
#print axioms complete_good
#print axioms recover
#print axioms complete_injective
#print axioms complete_length
#print axioms parity_example
end LeanMathProofs.Range1701_1750.N1744

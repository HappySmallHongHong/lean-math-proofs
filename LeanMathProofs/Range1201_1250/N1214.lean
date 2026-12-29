import Mathlib.Data.Fin.Basic

/-! Fudenberg and Levine, Econometrica 61 (1993), 523–545,
definition of self-confirming equilibrium: own action is a best response
to a belief consistent with actual play on the realized path. Here the
pure-strategy deterministic two-stage game: player one may stay or enter,
then player two chooses a binary action only if entered. Payoff of stay
independent of the unobserved second move. -/
namespace LeanMathProofs.Range1201_1250.N1214

structure Game where
  stayPay : ℤ
  followerStay : ℤ
  enterPay : Bool → ℤ
  followerEnter : Bool → ℤ

def firstPay (g : Game) (enter action : Bool) : ℤ :=
  if enter then g.enterPay action else g.stayPay

def secondPay (g : Game) (enter action : Bool) : ℤ :=
  if enter then g.followerEnter action else g.followerStay

def Nash (g : Game) (enter action : Bool) : Prop :=
  (∀ e, firstPay g e action ≤ firstPay g enter action) ∧
  (∀ a, secondPay g enter a ≤ secondPay g enter action)

def SelfConfirming (g : Game) (enter action belief : Bool) : Prop :=
  (∀ e, firstPay g e belief ≤ firstPay g enter belief) ∧
  (∀ a, secondPay g enter a ≤ secondPay g enter action) ∧
  (enter = true → belief = action)

theorem nash_selfConfirming (g : Game) (e a : Bool) (h : Nash g e a) :
    SelfConfirming g e a a := ⟨h.1,h.2,fun _ => rfl⟩

theorem onPath_nash (g : Game) (e a b : Bool)
    (he : e = true) (h : SelfConfirming g e a b) : Nash g e a := by
  have hba := h.2.2 he
  subst b
  exact ⟨h.1,h.2.1⟩

def model : Game := ⟨1,0,fun a => if a then 2 else 0,fun a => if a then 1 else 0⟩

theorem offPath_countermodel :
    SelfConfirming model false true false ∧ ¬ Nash model false true := by
  unfold SelfConfirming Nash firstPay secondPay model
  decide

#print axioms nash_selfConfirming
#print axioms onPath_nash
#print axioms offPath_countermodel
end LeanMathProofs.Range1201_1250.N1214

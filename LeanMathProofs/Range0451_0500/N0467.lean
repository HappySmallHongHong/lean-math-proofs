import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

namespace LeanMathProofs.Range0451_0500.N0467

abbrev Point := Fin 16
abbrev Triple := Point × Point × Point

def row (p : Point) : ℤ := p.val/4
def col (p : Point) : ℤ := p.val%4

def collinear (a b c : Point) : Prop :=
    (row b-row a)*(col c-col a)=(row c-row a)*(col b-col a)

def allTriples : Finset Triple := Finset.univ.filter (fun p => p.1<p.2.1 ∧ p.2.1<p.2.2)
def favorable : Finset Triple := allTriples.filter (fun p =>
    (row p.2.1-row p.1)*(col p.2.2-col p.1)=(row p.2.2-row p.1)*(col p.2.1-col p.1))

theorem membership (a b c : Point) : (a,b,c)∈favorable ↔ a<b ∧ b<c ∧ collinear a b c := by
  simp [favorable,allTriples,collinear,and_assoc]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem counts : allTriples.card=560 ∧ favorable.card=44 := by decide +kernel

theorem probability : (favorable.card:ℚ)/allTriples.card=11/140 := by
  rw [counts.1,counts.2]; norm_num

#print axioms membership
#print axioms counts
#print axioms probability
end LeanMathProofs.Range0451_0500.N0467

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

namespace LeanMathProofs.Range0551_0600.N0585

abbrev Coeff := Fin 3 × Fin 3 × Fin 3 × Fin 3
abbrev Point := ℤ × ℤ × ℤ

def barycentric : Finset Coeff := Finset.univ.filter
  (fun p => p.1.val+p.2.1.val+p.2.2.1.val+p.2.2.2.val=2)

def point (p : Coeff) : Point :=
  let a : ℤ := p.1.val
  let b : ℤ := p.2.1.val
  let c : ℤ := p.2.2.1.val
  let d : ℤ := p.2.2.2.val
  (a+b-c-d,a-b+c-d,a-b-c+d)

def centers : Finset Point := barycentric.image point

def distSq (p q : Point) : ℤ :=
  (p.1-q.1)^2+(p.2.1-q.2.1)^2+(p.2.2-q.2.2)^2

def touches : Finset (Point×Point) := (centers ×ˢ centers).filter
  (fun pq => distSq pq.1 pq.2=8)

theorem counts : centers.card=10 ∧ touches.card=48 := by decide +kernel

theorem no_overlap : ((centers ×ˢ centers).filter (fun pq =>
    pq.1≠pq.2 ∧ distSq pq.1 pq.2<8)).card=0 := by decide +kernel

theorem contact_count : touches.card/2=24 := by rw [counts.2]

#print axioms counts
#print axioms no_overlap
#print axioms contact_count
end LeanMathProofs.Range0551_0600.N0585

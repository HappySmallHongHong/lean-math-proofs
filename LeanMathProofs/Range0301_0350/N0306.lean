import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.Basic
/-! Bose, Strongly regular graphs, partial geometries and partially
balanced designs (1963), https://msp.org/pjm/1963/13-2/pjm-v13-n2-p04-p.pdf .
A finite partial geometry pg(s,t,α) has unique joining lines, regular
degrees, and exactly α neighbours on a nonincident line.
For α=1 every three pairwise collinear points share a line.
-/
namespace LeanMathProofs.Range0301_0350.N0306
open Finset

structure PG (P L : Type) [Fintype P] [Fintype L] where
  nonemptyP : Nonempty P
  nonemptyL : Nonempty L
  inc : P → L → Bool
  s : Nat
  t : Nat
  alpha : Nat
  sPos : 0 < s
  tPos : 0 < t
  alphaPos : 0 < alpha
  uniqueLine : ∀ p q l m, p ≠ q → inc p l = true → inc q l = true →
    inc p m = true → inc q m = true → l=m
  lineSize : ∀ l, (univ.filter fun p => inc p l = true).card = s+1
  pointSize : ∀ p, (univ.filter fun l => inc p l = true).card = t+1
  neighbours : ∀ p l, inc p l = false →
    ((univ : Finset P).filter (fun q => inc q l = true ∧
      (∃ m : L, inc p m = true ∧ inc q m = true))).card = alpha

variable {P L : Type} [Fintype P] [Fintype L] (G : PG P L)
theorem triangleCollinear (ha : G.alpha = 1) (p q r : P) (l m n : L)
    (hqr : q ≠ r)
    (hql : G.inc q l = true) (hrl : G.inc r l = true)
    (hpm : G.inc p m = true) (hqm : G.inc q m = true)
    (hpn : G.inc p n = true) (hrn : G.inc r n = true) :
    G.inc p l = true := by
  classical
  cases h : G.inc p l
  · let S := (univ : Finset P).filter (fun x => G.inc x l = true ∧
      (∃ k : L, G.inc p k = true ∧ G.inc x k = true))
    have hc : S.card = 1 := by simpa [S,ha] using G.neighbours p l h
    have hq : q ∈ S := by
      simp only [S,mem_filter,mem_univ,true_and,hql]
      exact ⟨m,hpm,hqm⟩
    have hr : r ∈ S := by
      simp only [S,mem_filter,mem_univ,true_and,hrl]
      exact ⟨n,hpn,hrn⟩
    obtain ⟨x,hx⟩ := card_eq_one.mp hc
    rw [hx] at hq hr
    exact False.elim (hqr ((mem_singleton.mp hq).trans (mem_singleton.mp hr).symm))
  · rfl

def grid (p l : Fin 4) : Bool :=
  if l.val < 2 then decide (p.val / 2 = l.val) else decide (p.val % 2 = l.val - 2)

def model : PG (Fin 4) (Fin 4) where
  nonemptyP := ⟨0⟩
  nonemptyL := ⟨0⟩
  inc := grid
  s := 1
  t := 1
  alpha := 1
  sPos := by decide
  tPos := by decide
  alphaPos := by decide
  uniqueLine := by decide
  lineSize := by decide
  pointSize := by decide
  neighbours := by decide

#print axioms triangleCollinear
#print axioms model
end LeanMathProofs.Range0301_0350.N0306

import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Tactic

/-! Kehayopulu and Tsingelis, On ordered left groups, Lobachevskii J Math 18
(2005) 131–137, Theorem 3 p.136. https://www.emis.de/ft/48787#page=6.
Ordered right cancellation is order-reflecting right multiplication. -/
namespace LeanMathProofs.Range1201_1250.N1212
variable {S : Type*} [Semigroup S] [PartialOrder S]
def LeftSimple : Prop := ∀ a b : S, ∃ z : S, b≤z*a
def Regular : Prop := ∀ a : S, ∃ x : S, a≤a*x*a
def RightCancel : Prop := ∀ a b c : S, a*c≤b*c → a≤b
def LeftGroup : Prop := (LeftSimple (S:=S)) ∧ (RightCancel (S:=S))

theorem equivalence
    (hL : ∀ a b c : S, b≤c → a*b≤a*c) :
    LeftGroup (S:=S) ↔ Regular (S:=S) ∧ RightCancel (S:=S) := by
  constructor
  · rintro ⟨hS,hC⟩
    refine ⟨?_,hC⟩
    intro a
    obtain ⟨y,hy⟩ := hS a a
    have H : a*a≤(a*y)*a := by simpa [mul_assoc] using hL a a (y*a) hy
    have H' := hC a (a*y) a H
    obtain ⟨x,hx⟩ := hS a y
    refine ⟨x,le_trans H' ?_⟩
    simpa [mul_assoc] using hL a y (x*a) hx
  · rintro ⟨hS,hC⟩
    refine ⟨?_,hC⟩
    intro a b
    obtain ⟨y,hy⟩ := hS (b*a)
    have E : b*a≤((b*a)*y*b)*a := by simpa [mul_assoc] using hy
    have H := hC b ((b*a)*y*b) a E
    have H₃ : (b*y)*b≤(b*y)*((b*a)*y*b) := hL (b*y) b ((b*a)*y*b) H
    have H₄ : b*(y*b)≤(((b*y)*b)*a)*(y*b) := by simpa [mul_assoc] using H₃
    exact ⟨(b*y)*b,hC b (((b*y)*b)*a) (y*b) H₄⟩

#print axioms equivalence
end LeanMathProofs.Range1201_1250.N1212

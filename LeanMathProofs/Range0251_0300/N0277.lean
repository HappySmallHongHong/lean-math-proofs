import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
/-!
# CSMC 2023 B2(b)
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2023/2023CSMC.html
Lattice points strictly inside the half-integer-bounded rectangle have
integer coordinates 1≤x,y≤99. On y=5x/3+b (b integer), the equation
3y=5x+3b forces x=3k, y=5k+b, 1≤k≤33. A unique k encodes each point.
At least 15 points occur precisely when the cardinality of this finite
set of k is at least 15. The maximum intercept is 24.
-/
namespace LeanMathProofs.Range0251_0300.N0277
open Finset
def indices (b : ℤ) : Finset ℤ :=
    (Finset.Icc 1 33).filter fun k => 1≤5*k+b ∧ 5*k+b≤99
theorem coordinate_equivalence (b x y : ℤ) :
    (1≤x ∧ x≤99 ∧ 1≤y ∧ y≤99 ∧ 3*y=5*x+3*b) ↔
    ∃ k ∈ indices b, x=3*k ∧ y=5*k+b := by
  constructor
  · rintro ⟨hx,hx',hy,hy',he⟩
    refine ⟨x/3,?_,by omega,by omega⟩
    simp [indices]
    omega
  · rintro ⟨k,hk,rfl,rfl⟩
    simp [indices] at hk
    omega

theorem maximum_intercept :
    15≤(indices 24).card ∧ ∀ b : ℤ, 15≤(indices b).card → b≤24 := by
  constructor
  · decide
  · intro b hb
    by_contra! hgt
    have hs : indices b ⊆ Finset.Icc 1 14 := by
      intro k hk
      simp [indices] at hk
      simp
      omega
    have hc := Finset.card_le_card hs
    have hc14 : (Finset.Icc (1:ℤ) 14).card=14 := by decide
    omega
#print axioms coordinate_equivalence
#print axioms maximum_intercept
end LeanMathProofs.Range0251_0300.N0277

import Mathlib.Tactic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Digits
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Defs

set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
/-! Official HMMT 2026-nov-genQ3. Original mathematical formalization.
Primary https://hmmt-archive.s3.amazonaws.com/tournaments/2026/nov/gen/problems.pdf#page=1
Official solution https://hmmt-archive.s3.amazonaws.com/tournaments/2026/nov/gen/solutions.pdf#page=2 -/
namespace LeanMathProofs.Range1851_1900.N1898
open BigOperators

def purchases (a b c t:ℕ) : ℕ := (if a≤t then 1 else 0)+(if b≤t then 1 else 0)+(if c≤t then 1 else 0)
def feasible (a b c:ℕ) : Prop := ∀ t:ℕ,1≤t→t≤15→t≤5*purchases a b c t
theorem criterion (a b c:ℕ) (ha:0<a) (hab:a<b) (hbc:b<c) (_hc:c≤15) : feasible a b c ↔ a=1∧b≤6∧c≤11 := by
  constructor
  · intro h
    have h1:=h 1 (by decide) (by decide)
    have h6:=h 6 (by decide) (by decide)
    have h11:=h 11 (by decide) (by decide)
    have e1:a=1:=by
      by_contra hn
      have aa:¬a≤1:=by omega
      have bb:¬b≤1:=by omega
      have cc:¬c≤1:=by omega
      simp [purchases,aa,bb,cc] at h1
    have e2:b≤6:=by
      by_contra hn
      have bb:¬b≤6:=by omega
      have cc:¬c≤6:=by omega
      simp [purchases,e1,bb,cc] at h6
    have e3:c≤11:=by
      by_contra hn
      have cc:¬c≤11:=by omega
      have bb:b≤11:=by omega
      simp [purchases,e1,bb,cc] at h11
    exact ⟨e1,e2,e3⟩
  · rintro ⟨h1,h2,h3⟩ t ht hT
    unfold purchases
    split_ifs <;> omega
def pairs : List (ℕ×ℕ) := (List.range 12).flatMap fun b=>(List.range 12).filterMap fun c=>if 1<b ∧ b<c ∧ b≤6 then some (b,c) else none
theorem pair_count : pairs.length=35 := by decide
theorem pair_spec (b c:ℕ) : (b,c)∈pairs ↔ 1<b∧b<c∧b≤6∧c≤11 := by
  simp only [pairs,List.mem_flatMap,List.mem_filterMap,List.mem_range]
  constructor
  · rintro ⟨x,hx,y,hy,h⟩
    split at h
    · rename_i hh; cases h; omega
    · contradiction
  · intro h
    refine ⟨b,by omega,c,by omega,?_⟩
    simp [h]

#print axioms criterion
#print axioms pair_count
#print axioms pair_spec
end LeanMathProofs.Range1851_1900.N1898

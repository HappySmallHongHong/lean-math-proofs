import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.NormNum
namespace LeanMathProofs.Range0201_0250.N0229
-- Ten unordered pairs, ordered lexicographically: 01,02,03,04,12,13,14,23,24,34.
structure Alliances where
  e01 : Bool
  e02 : Bool
  e03 : Bool
  e04 : Bool
  e12 : Bool
  e13 : Bool
  e14 : Bool
  e23 : Bool
  e24 : Bool
  e34 : Bool

def degrees (e : Alliances) : Fin 5 → ℕ
| 0 => e.e01.toNat+e.e02.toNat+e.e03.toNat+e.e04.toNat
| 1 => e.e01.toNat+e.e12.toNat+e.e13.toNat+e.e14.toNat
| 2 => e.e02.toNat+e.e12.toNat+e.e23.toNat+e.e24.toNat
| 3 => e.e03.toNat+e.e13.toNat+e.e23.toNat+e.e34.toNat
| 4 => e.e04.toNat+e.e14.toNat+e.e24.toNat+e.e34.toNat
def same (e : Alliances) (i j : Fin 5) := if degrees e i = degrees e j then (1:ℕ) else 0
def pairs (e : Alliances) : ℕ :=
  same e 0 1 + same e 0 2 + same e 0 3 + same e 0 4 +
  same e 1 2 + same e 1 3 + same e 1 4 +
  same e 2 3 + same e 2 4 + same e 3 4
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem exhaustive : ∀ a b c d e f g h i j : Bool,
    1 ≤ pairs ⟨a,b,c,d,e,f,g,h,i,j⟩ := by decide +kernel
theorem lower (e : Alliances) : 1≤pairs e := by cases e; apply exhaustive
theorem attained : ∃ e : Alliances, pairs e=1 := by
  exact ⟨⟨true,true,true,true,true,true,false,false,false,false⟩,by decide⟩
end LeanMathProofs.Range0201_0250.N0229
#print axioms LeanMathProofs.Range0201_0250.N0229.lower
#print axioms LeanMathProofs.Range0201_0250.N0229.attained

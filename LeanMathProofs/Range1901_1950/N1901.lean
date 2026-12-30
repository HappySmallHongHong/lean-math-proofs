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
/-! Official HMMT 2026-nov-gutsQ3. Original mathematical formalization.
Primary https://hmmt-archive.s3.amazonaws.com/tournaments/2026/nov/guts/problems.pdf#page=1
Official solution https://hmmt-archive.s3.amazonaws.com/tournaments/2026/nov/guts/solutions.pdf#page=1 -/
namespace LeanMathProofs.Range1901_1950.N1901
open BigOperators

def near (a b:ℕ):Prop := a+1=b∨b+1=a
theorem triple_block (a b c:ℕ) (h1:a<b) (h2:b<c) (ha:near a b∨near a c) (hc:near c a∨near c b):b=a+1∧c=a+2 := by unfold near at *; omega
def separated (a b:ℕ):Prop:=a+2<b∨b+2<a
theorem separated_of_disjoint (a b:ℕ) (h:∀ x,a≤x→x≤a+2→¬(b≤x∧x≤b+2)):separated a b := by
  unfold separated
  by_contra! he
  by_cases hab:a≤b
  · exact h b hab (by omega) ⟨le_rfl,by omega⟩
  · exact h a le_rfl (by omega) ⟨by omega,by omega⟩
theorem starts (a b c:ℕ) (ha:a+2<9) (hb:b+2<9) (hc:c+2<9)
 (hab:separated a b) (hac:separated a c) (hbc:separated b c) :
 (a=0∧b=3∧c=6)∨(a=0∧b=6∧c=3)∨(a=3∧b=0∧c=6)∨(a=3∧b=6∧c=0)∨(a=6∧b=0∧c=3)∨(a=6∧b=3∧c=0) := by
  unfold separated at *
  omega
def valid (a b c:ℕ):Prop := a+2<9∧b+2<9∧c+2<9∧separated a b∧separated a c∧separated b c
instance (a b c:ℕ):Decidable (valid a b c) := by unfold valid separated; infer_instance
def blocks : List (ℕ×ℕ×ℕ) := (List.range 7).flatMap fun a=>(List.range 7).flatMap fun b=>(List.range 7).filterMap fun c=>if valid a b c then some (a,b,c) else none
theorem block_spec (a b c:ℕ) : (a,b,c)∈blocks ↔ valid a b c := by
  simp only [blocks,List.mem_flatMap,List.mem_filterMap,List.mem_range]
  constructor
  · rintro ⟨x,hx,y,hy,z,hz,h⟩
    split at h
    · rename_i hh; cases h; exact hh
    · contradiction
  · intro h
    have ha:=h.1
    have hb:=h.2.1
    have hc:=h.2.2.1
    refine ⟨a,by omega,b,by omega,c,by omega,?_⟩
    simp [h]
theorem count : blocks.length=6 := by decide
theorem exact_words : blocks=[(0,3,6),(0,6,3),(3,0,6),(3,6,0),(6,0,3),(6,3,0)] := by decide

#print axioms triple_block
#print axioms separated_of_disjoint
#print axioms starts
#print axioms block_spec
#print axioms count
#print axioms exact_words
end LeanMathProofs.Range1901_1950.N1901

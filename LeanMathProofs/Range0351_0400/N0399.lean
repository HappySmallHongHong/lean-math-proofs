import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
/-!
# CIMC 2017 A6
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2017/2017CIMC.html
Label the six cells row-major; the top middle is fixed R=0 and other
five vary among R,S,T represented by 0,1,2. There are four horizontal
and three vertical adjacency pairs. The exact filter accepts if at
least one of these seven adjacent cell pairs has equal labels.
The finite tuple enumeration uniquely describes every completion.
-/
namespace LeanMathProofs.Range0351_0400.N0399
def completions : Finset (ℕ×ℕ×ℕ×ℕ×ℕ) :=
  (Finset.range 3) ×ˢ ((Finset.range 3) ×ˢ ((Finset.range 3) ×ˢ
    ((Finset.range 3) ×ˢ (Finset.range 3))))
def good (t : ℕ×ℕ×ℕ×ℕ×ℕ) : Prop :=
  let (a,b,c,d,e) := t
  a=0 ∨ b=0 ∨ c=d ∨ d=e ∨ a=c ∨ d=0 ∨ b=e
instance (t : ℕ×ℕ×ℕ×ℕ×ℕ) : Decidable (good t) := by
  unfold good
  infer_instance
def qualifying : Finset (ℕ×ℕ×ℕ×ℕ×ℕ) := completions.filter good
theorem completion_spec (a b c d e : ℕ) :
    (a,b,c,d,e)∈qualifying ↔ a<3 ∧ b<3 ∧ c<3 ∧ d<3 ∧ e<3 ∧
      (a=0 ∨ b=0 ∨ c=d ∨ d=e ∨ a=c ∨ d=0 ∨ b=e) := by
  simp [qualifying,completions,good,and_assoc]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem count : qualifying.card=225 := by decide
#print axioms completion_spec
#print axioms count
end LeanMathProofs.Range0351_0400.N0399

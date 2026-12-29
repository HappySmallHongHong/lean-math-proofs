import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
namespace LeanMathProofs.Range0251_0300.N0293
-- 1 means green, 0 gold; the odd number of gold in each L means
-- green parity is even and next-row right cell is the sum modulo 2.
def row : ℕ → ℕ → Bool
| 0,j => decide (j=1)
| _+1,0 => false
| i+1,j+1 => xor (row i j) (row i (j+1))
theorem goldParity_iff (a b c : Bool) :
    (((!a).toNat+(!b).toNat+(!c).toNat)%2=1) ↔ c=xor a b := by
  cases a <;> cases b <;> cases c <;> decide
def Valid (g : ℕ → ℕ → Bool) : Prop :=
  (∀ i<20,g i 0=false) ∧ (∀ j<21,g 0 j=decide (j=1)) ∧
  (∀ i j, i+1<20 → j+1<21 → g (i+1) (j+1)=xor (g i j) (g i (j+1)))
theorem unique (g : ℕ → ℕ → Bool) (h : Valid g) (i j : ℕ)
    (hi : i<20) (hj : j<21) : g i j=row i j := by
  induction i generalizing j with
  | zero => exact h.2.1 j hj
  | succ i ih =>
    cases j with
    | zero => exact h.1 (i+1) hi
    | succ j =>
      rw [h.2.2 i j hi hj,row,ih j (by omega) (by omega),ih (j+1) (by omega) hj]
def greens (g : ℕ→ℕ→Bool) : Finset (Fin 20 × Fin 21) :=
  Finset.univ.filter (fun p => g p.1.val p.2.val=true)
-- Explicit bitmask certificate of the 20 rows.
def model (i j : ℕ) : Bool := ([2,6,10,30,34,102,170,510,514,1542,2570,7710,8738,26214,43690,131070,131074,393222,655370,1966110].getD i 0).testBit j

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem finite_left : ∀ i : Fin 20, model i.val 0=false := by decide +kernel
private theorem finite_top : ∀ j : Fin 21, model 0 j.val=decide (j.val=1) := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem finite_recurrence : ∀ i : Fin 19, ∀ j : Fin 20,
    model (i.val+1) (j.val+1)=xor (model i.val j.val) (model i.val (j.val+1)) := by decide +kernel
theorem model_valid : Valid model := by
  refine ⟨?_,?_,?_⟩
  · intro i hi; exact finite_left ⟨i,hi⟩
  · intro j hj; exact finite_top ⟨j,hj⟩
  · intro i j hi hj; exact finite_recurrence ⟨i,by omega⟩ ⟨j,by omega⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem count_model : (greens model).card=99 := by decide +kernel
theorem count (g : ℕ→ℕ→Bool) (h : Valid g) : (greens g).card=99 := by
  have he : greens g=greens model := by
    ext p
    simp only [greens,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [unique g h p.1.val p.2.val p.1.isLt p.2.isLt,
      ← unique model model_valid p.1.val p.2.val p.1.isLt p.2.isLt]
  rw [he,count_model]
-- French statement in original issue has conflicting left-column and top-left color.
theorem french_conflict (g : ℕ→ℕ→Bool)
    (hleft : ∀ i<20, g i 0=false) (htop : g 0 0=true) : False := by
  rw [hleft 0 (by decide)] at htop
  contradiction
end LeanMathProofs.Range0251_0300.N0293
#print axioms LeanMathProofs.Range0251_0300.N0293.unique
#print axioms LeanMathProofs.Range0251_0300.N0293.count_model
#print axioms LeanMathProofs.Range0251_0300.N0293.count
#print axioms LeanMathProofs.Range0251_0300.N0293.model_valid
#print axioms LeanMathProofs.Range0251_0300.N0293.french_conflict

#print axioms LeanMathProofs.Range0251_0300.N0293.goldParity_iff

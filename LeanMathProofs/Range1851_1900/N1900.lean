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
/-! Official HMMT 2026-nov-genQ9. Original mathematical formalization.
Primary https://hmmt-archive.s3.amazonaws.com/tournaments/2026/nov/gen/problems.pdf#page=1
Official solution https://hmmt-archive.s3.amazonaws.com/tournaments/2026/nov/gen/solutions.pdf#page=9 -/
namespace LeanMathProofs.Range1851_1900.N1900
open BigOperators

abbrev State := ℕ×ℕ×ℕ×ℕ×ℕ×ℕ×ℕ
def step (s:State) : State := (s.2.1,s.2.2.1,s.2.2.2.1,s.2.2.2.2.1,s.2.2.2.2.2.1,s.2.2.2.2.2.2,(s.2.2.2.2.2.2+10*s.1)%10000)
def initial : State := (1,1,1,1,1,1,1)
def advance (n:ℕ) (s:State) : State := Nat.rec s (fun _ t=>step t) n
theorem add_advance (m n:ℕ) (s:State) : advance (m+n) s=advance n (advance m s) := by
  induction n with
  | zero => rfl
  | succ n ih => change step (advance (m+n) s)=step (advance n (advance m s)); rw [ih]
def state (a:ℕ→ℕ) (n:ℕ) : State := (a n%10000,a (n+1)%10000,a (n+2)%10000,a (n+3)%10000,a (n+4)%10000,a (n+5)%10000,a (n+6)%10000)
theorem state_eq (a:ℕ→ℕ) (h0:∀ i,i<7→a i=1) (hr:∀ n,a (n+7)=a (n+6)+10*a n) : ∀ n,state a n=advance n initial := by
  intro n; induction n with
  | zero => simp [state,advance,initial,h0]
  | succ n ih =>
    change state a (n+1)=step (advance n initial)
    rw [←ih]
    unfold state step
    simp only [Nat.add_assoc]
    rw [hr n]
    simp [Nat.add_mod,Nat.mul_mod]
theorem chunk0 : advance 64 (1,1,1,1,1,1,1) = (3181,3391,9701,3111,4621,5231,5941) := by decide
theorem chunk64 : advance 64 (3181,3391,9701,3111,4621,5231,5941) = (8221,4831,1541,9351,9261,2271,9381) := by decide
theorem chunk128 : advance 64 (8221,4831,1541,9351,9261,2271,9381) = (6861,5871,8981,7191,1501,2911,2421) := by decide
theorem chunk192 : advance 64 (6861,5871,8981,7191,1501,2911,2421) = (3101,511,6021,631,5341,1151,9061) := by decide
theorem chunk256 : advance 64 (3101,511,6021,631,5341,1151,9061) = (941,2751,6661,3671,4781,991,3301) := by decide
theorem chunk320 : advance 64 (941,2751,6661,3671,4781,991,3301) = (4381,6591,4901,311,3821,6431,9141) := by decide
theorem chunk384 : advance 64 (4381,6591,4901,311,3821,6431,9141) = (7421,6031,4741,4551,6461,1471,581) := by decide
theorem chunk448 : advance 64 (7421,6031,4741,4551,6461,1471,581) = (4061,5071,181,391,6701,111,1621) := by decide
theorem chunk512 : advance 64 (4061,5071,181,391,6701,111,1621) = (8301,7711,5221,1831,8541,6351,6261) := by decide
theorem chunk576 : advance 64 (8301,7711,5221,1831,8541,6351,6261) = (4141,7951,3861,2871,5981,4191,8501) := by decide
theorem chunk640 : advance 64 (4141,7951,3861,2871,5981,4191,8501) = (5581,9791,101,7511,3021,7631,2341) := by decide
theorem chunk704 : advance 64 (5581,9791,101,7511,3021,7631,2341) = (6621,7231,7941,9751,3661,671,1781) := by decide
theorem chunk768 : advance 64 (6621,7231,7941,9751,3661,671,1781) = (1261,4271,1381,3591,1901,7311,821) := by decide
theorem chunk832 : advance 64 (1261,4271,1381,3591,1901,7311,821) = (3501,4911,4421,3031,1741,1551,3461) := by decide
theorem chunk896 : advance 64 (3501,4911,4421,3031,1741,1551,3461) = (7341,3151,1061,2071,7181,7391,3701) := by decide
theorem chunk960 : advance 64 (7341,3151,1061,2071,7181,7391,3701) = (6781,2991,5301,4711,2221,8831,5541) := by decide
theorem chunk1024 : advance 64 (6781,2991,5301,4711,2221,8831,5541) = (5821,8431,1141,4951,861,9871,2981) := by decide
theorem chunk1088 : advance 64 (5821,8431,1141,4951,861,9871,2981) = (8461,3471,2581,6791,7101,4511,21) := by decide
theorem chunk1152 : advance 64 (8461,3471,2581,6791,7101,4511,21) = (8701,2111,3621,4231,4941,6751,661) := by decide
theorem chunk1216 : advance 64 (8701,2111,3621,4231,4941,6751,661) = (541,8351,8261,1271,8381,591,8901) := by decide
theorem chunk1280 : advance 64 (541,8351,8261,1271,8381,591,8901) = (7981,6191,501,1911,1421,31,8741) := by decide
theorem chunk1344 : advance 64 (7981,6191,501,1911,1421,31,8741) = (5021,9631,4341,151,8061,9071,4181) := by decide
theorem chunk1408 : advance 64 (5021,9631,4341,151,8061,9071,4181) = (5661,2671,3781,9991,2301,1711,9221) := by decide
theorem chunk1472 : advance 64 (5661,2671,3781,9991,2301,1711,9221) = (3901,9311,2821,5431,8141,1951,7861) := by decide
theorem chunk1536 : advance 64 (3901,9311,2821,5431,8141,1951,7861) = (3741,3551,5461,471,9581,3791,4101) := by decide
theorem chunk1600 : advance 64 (3741,3551,5461,471,9581,3791,4101) = (9181,9391,5701,9111,621,1231,1941) := by decide
theorem chunk1664 : advance 64 (9181,9391,5701,9111,621,1231,1941) = (4221,831,7541,5351,5261,8271,5381) := by decide
theorem chunk1728 : advance 64 (4221,831,7541,5351,5261,8271,5381) = (2861,1871,4981,3191,7501,8911,8421) := by decide
theorem chunk1792 : advance 64 (2861,1871,4981,3191,7501,8911,8421) = (9101,6511,2021,6631,1341,7151,5061) := by decide
theorem chunk1856 : advance 64 (9101,6511,2021,6631,1341,7151,5061) = (6941,8751,2661,9671,781,6991,9301) := by decide
theorem chunk1920 : advance 64 (6941,8751,2661,9671,781,6991,9301) = (381,2591,901,6311,9821,2431,5141) := by decide
theorem chunk1984 : advance 35 (381,2591,901,6311,9821,2431,5141) = (2231,2941,4751,8661,5671,6781,2991) := by decide
theorem final_state : advance 2019 initial=(2231,2941,4751,8661,5671,6781,2991) := by
  rw [show (2019:ℕ)=64+64+64+64+64+64+64+64+64+64+64+64+64+64+64+64+64+64+64+64+64+64+64+64+64+64+64+64+64+64+64+35 by decide]
  simp only [add_advance,initial,chunk0,chunk64,chunk128,chunk192,chunk256,chunk320,chunk384,chunk448,chunk512,chunk576,chunk640,chunk704,chunk768,chunk832,chunk896,chunk960,chunk1024,chunk1088,chunk1152,chunk1216,chunk1280,chunk1344,chunk1408,chunk1472,chunk1536,chunk1600,chunk1664,chunk1728,chunk1792,chunk1856,chunk1920,chunk1984]
theorem answer (a:ℕ→ℕ) (h0:∀ i,i<7→a i=1) (hr:∀ n,a (n+7)=a (n+6)+10*a n) : a 2025%10000=2991 := by
  have h:=congrArg (fun s:State=>s.2.2.2.2.2.2) (state_eq a h0 hr 2019)
  rw [final_state] at h
  exact h

#print axioms add_advance
#print axioms state_eq
#print axioms chunk0
#print axioms chunk64
#print axioms chunk128
#print axioms chunk192
#print axioms chunk256
#print axioms chunk320
#print axioms chunk384
#print axioms chunk448
#print axioms chunk512
#print axioms chunk576
#print axioms chunk640
#print axioms chunk704
#print axioms chunk768
#print axioms chunk832
#print axioms chunk896
#print axioms chunk960
#print axioms chunk1024
#print axioms chunk1088
#print axioms chunk1152
#print axioms chunk1216
#print axioms chunk1280
#print axioms chunk1344
#print axioms chunk1408
#print axioms chunk1472
#print axioms chunk1536
#print axioms chunk1600
#print axioms chunk1664
#print axioms chunk1728
#print axioms chunk1792
#print axioms chunk1856
#print axioms chunk1920
#print axioms chunk1984
#print axioms final_state
#print axioms answer
end LeanMathProofs.Range1851_1900.N1900

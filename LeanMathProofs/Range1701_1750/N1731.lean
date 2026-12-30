import Mathlib
namespace LeanMathProofs.Range1701_1750.N1731
/- Kuloğlu and Özkan, JCMCC128 (2026), Theorem2.4 and Corollary2.6 source examples. Companion orbit, least returns modulo 2,3,4,6. -/
abbrev State := ℕ × ℕ × ℕ
def initial : State := (0,1,1)
def step (m : ℕ) (s : State) : State := (s.2.1,s.2.2,(s.1+2*s.2.2)%m)
def orbit (m : ℕ) : ℕ → State
| 0 => initial
| n+1 => step m (orbit m n)
def leastReturn (m p : ℕ) : Prop := 0<p ∧ orbit m p=initial ∧
  (List.range (p-1)).all (fun i=>orbit m (i+1)!=initial)=true
theorem exact2 : leastReturn 2 3 := by unfold leastReturn; decide
theorem exact3 : leastReturn 3 13 := by unfold leastReturn; decide
theorem exact4 : leastReturn 4 6 := by unfold leastReturn; decide
theorem exact6 : leastReturn 6 39 := by unfold leastReturn; decide
theorem lcm_case : Nat.lcm 3 13=39 := by decide
theorem return_repeats (m p : ℕ) (hp : orbit m p=initial) (n : ℕ) :
    orbit m (p+n)=orbit m n := by
  induction n with
  | zero => simpa [orbit] using hp
  | succ n ih =>
    rw [Nat.add_succ,orbit,orbit,ih]
theorem no_earlier (m p i:ℕ) (h:leastReturn m p) (hi : 0 < i) (hip:i < p) : orbit m i≠initial := by
  have hh:=List.all_eq_true.mp h.2.2 (i-1) (List.mem_range.mpr (by omega))
  have he : i-1+1=i := by omega
  rw [he] at hh
  simpa using hh
#print axioms no_earlier
#print axioms exact2
#print axioms exact3
#print axioms exact4
#print axioms exact6
#print axioms lcm_case
#print axioms return_repeats
end LeanMathProofs.Range1701_1750.N1731

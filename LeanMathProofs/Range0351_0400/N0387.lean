import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic
namespace LeanMathProofs.Range0351_0400.N0387
def written (a b c d : ℕ) : ℕ :=
    295232799*10^30 + c*10^29 + d*10^28 + 96041408476186096435*10^8 + a*10^7 + b*10^6
theorem solution (a b c d : ℕ) (ha : a<10) (hb : b<10) (hc : c<10) (hd : d<10) :
    Nat.factorial 34=written a b c d ↔ a=2∧b=0∧c=0∧d=3 := by
  constructor
  · intro h
    norm_num [written,Nat.factorial] at h
    omega
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    decide
#print axioms solution
end LeanMathProofs.Range0351_0400.N0387

import Mathlib.Tactic.NormNum
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Push
import Mathlib.Tactic.Linarith

namespace LeanMathProofs.Range0001_0050.N0042
set_option maxHeartbeats 1000000 in
theorem solution (a b c d e : ℕ)
    (ha : 0<a) (he : 0<e) (ha' : a<10) (hb : b<10) (hc : c<10) (hd : d<10) (he' : e<10) :
    10000*a+1000*b+100*c+10*d+e =
      4*(10000*e+1000*d+100*c+10*b+a) ↔
    a=8 ∧ b=7 ∧ c=9 ∧ d=1 ∧ e=2 := by
  constructor
  · intro h
    have hlead : a ≥ 4*e := by omega
    have hcast := congrArg (fun k : ℕ => (k : ZMod 10)) h
    push_cast at hcast
    have hz : (e : ZMod 10) = ((4*a : ℕ) : ZMod 10) := by
      push_cast
      simpa only [show (10000 : ZMod 10) = 0 by decide,
        show (1000 : ZMod 10) = 0 by decide, show (100 : ZMod 10) = 0 by decide,
        show (10 : ZMod 10) = 0 by decide, zero_mul, zero_add] using hcast
    have hm := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hz
    have hAE : a=8 ∧ e=2 := by
      clear h hcast hz
      omega
    obtain ⟨rfl,rfl⟩ := hAE
    clear hcast hz hm hlead
    have hsmall : 32*b = 10*c+133*d+1 := by omega
    clear h
    have hd1 : d = 1 := by omega
    subst d
    have hb' : b=7 := by omega
    subst b
    have hc' : c=9 := by omega
    subst c
    decide
  · rintro ⟨rfl,rfl,rfl,rfl,rfl⟩
    decide
end LeanMathProofs.Range0001_0050.N0042
#print axioms LeanMathProofs.Range0001_0050.N0042.solution

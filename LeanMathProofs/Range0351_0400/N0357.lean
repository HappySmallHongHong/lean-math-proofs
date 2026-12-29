import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.NormNum
namespace LeanMathProofs.Range0351_0400.N0357
def Valid (a b c : ℕ) : Prop := 0<a∧0<b∧0<c∧a+b+c+Nat.gcd a (Nat.gcd b c)=18
def choices : Finset (Fin 18 × Fin 18 × Fin 18) :=
  Finset.univ.filter (fun p => 0<p.1.val∧0<p.2.1.val∧0<p.2.2.val∧
    p.1.val+p.2.1.val+p.2.2.val+Nat.gcd p.1.val (Nat.gcd p.2.1.val p.2.2.val)=18)
theorem complete (a b c : ℕ) (h : Valid a b c) :
    ∃ p∈choices, p.1.val=a ∧ p.2.1.val=b ∧ p.2.2.val=c := by
  obtain ⟨ha,hb,hc,hs⟩ := h
  refine ⟨(⟨a,by omega⟩,⟨b,by omega⟩,⟨c,by omega⟩),?_,rfl,rfl,rfl⟩
  simp only [choices,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨ha,hb,hc,hs⟩
theorem sound (p : Fin 18 × Fin 18 × Fin 18) (hp:p∈choices) :
    Valid p.1.val p.2.1.val p.2.2.val := by
  simpa [choices,Valid] using hp
set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem count : choices.card=144 := by decide +kernel
end LeanMathProofs.Range0351_0400.N0357
#print axioms LeanMathProofs.Range0351_0400.N0357.complete
#print axioms LeanMathProofs.Range0351_0400.N0357.sound
#print axioms LeanMathProofs.Range0351_0400.N0357.count

import Mathlib
set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
namespace LeanMathProofs.Range1951_2000.N1974
open BigOperators

/-! UKMT MOG 2026 Q5, impossibility by mod-eight parity and infinite descent. -/
theorem parity (a x d:ℕ) (h:d^2=3*a^2+2*x^2) : a%2=0 ∧ x%2=0 ∧ d%2=0 := by
 have hm : (d%8)^2%8=(3*(a%8)^2+2*(x%8)^2)%8 := by
  simpa [Nat.pow_mod,Nat.add_mod,Nat.mul_mod] using congrArg (fun n:ℕ=>n%8) h
 have hc : ∀ a x d:Fin 8, d.val^2%8=(3*a.val^2+2*x.val^2)%8 → a.val%2=0 ∧ x.val%2=0 ∧ d.val%2=0 := by decide
 have h' := hc ⟨a%8,Nat.mod_lt _ (by decide)⟩ ⟨x%8,Nat.mod_lt _ (by decide)⟩ ⟨d%8,Nat.mod_lt _ (by decide)⟩ hm
 change a%8%2=0 ∧ x%8%2=0 ∧ d%8%2=0 at h'
 omega
theorem impossible (a:ℕ) : ∀ x d:ℕ, 0<a→d^2≠3*a^2+2*x^2 := by
 induction a using Nat.strong_induction_on with
 | h a ih =>
  intro x d ha eq
  obtain ⟨pa,px,pd⟩:=parity a x d eq
  have ea:a=2*(a/2) := by omega
  have ex:x=2*(x/2) := by omega
  have ed:d=2*(d/2) := by omega
  have hsmall:a/2<a := by omega
  have hpos:0<a/2 := by omega
  apply ih (a/2) hsmall (x/2) (d/2) hpos
  have h1 : d=2*(d/2) := ed
  nlinarith [congrArg (fun z:ℕ=>z^2) ea,congrArg (fun z:ℕ=>z^2) ex,congrArg (fun z:ℕ=>z^2) ed]
theorem diagonal (a x d:ℕ) (hx:x<a) (ha:0<a) : d^2≠(a-x)^2+a^2+(a+x)^2 := by
 intro h
 apply impossible a x d ha
 have hsub:a-x+x=a:=Nat.sub_add_cancel (Nat.le_of_lt hx)
 nlinarith
#print axioms parity
#print axioms impossible
#print axioms diagonal
end LeanMathProofs.Range1951_2000.N1974

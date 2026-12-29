import Mathlib

namespace LeanMathProofs.Range1501_1550.N1530

/-- Sum of permutations of a,b,c before a fixed last digit d. -/
def suffixSum (a b c d : ℕ) : ℕ :=
  (1000*a+100*b+10*c+d)+(1000*a+100*c+10*b+d)+
  (1000*b+100*a+10*c+d)+(1000*b+100*c+10*a+d)+
  (1000*c+100*a+10*b+d)+(1000*c+100*b+10*a+d)

theorem suffix_formula (a b c d : ℕ) : suffixSum a b c d=2220*(a+b+c)+6*d := by
  unfold suffixSum; ring

def procopio (a b c d : ℕ) : ℕ :=
  (if a%2=0 then suffixSum b c d a else 0)+
  (if b%2=0 then suffixSum a c d b else 0)+
  (if c%2=0 then suffixSum a b d c else 0)+
  (if d%2=0 then suffixSum a b c d else 0)

def evenCount (a b c d : ℕ) : ℕ :=
  ([a,b,c,d].filter (fun n => n%2=0)).length

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem digits : ∀ a b c d : Fin 10,
  (0<a ∧ a<b ∧ b<c ∧ c<d ∧ evenCount a b c d=2 ∧ procopio a b c d=48876) ↔
  (a.val=1 ∧ b.val=2 ∧ c.val=4 ∧ d.val=7) ∨
  (a.val=2 ∧ b.val=3 ∧ c.val=4 ∧ d.val=5) := by decide

#print axioms suffix_formula
#print axioms digits

end LeanMathProofs.Range1501_1550.N1530

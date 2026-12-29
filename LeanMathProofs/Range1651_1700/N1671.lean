import Mathlib
namespace LeanMathProofs.Range1651_1700.N1671
/- Chih and Scull, EJGTA 14(1) Proposition 2.1: identify parallel
edges by equal endpoints; section choosing one representative and
retraction preserve endpoints. Endpoint map abstract, no homotopy
category reconstruction asserted. -/
variable {E V : Type*}
def edgeSetoid (endp : E → V × V) : Setoid E where
  r e f := endp e = endp f
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h k => h.trans k⟩

def endpoints (endp : E → V × V) : Quotient (edgeSetoid endp) → V × V :=
  Quotient.lift endp (fun _ _ h => h)

noncomputable def representative (endp : E → V × V) :
    Quotient (edgeSetoid endp) → E := Quotient.out

theorem representative_retract (endp : E → V × V)
    (q : Quotient (edgeSetoid endp)) :
    Quotient.mk (edgeSetoid endp) (representative endp q) = q := Quotient.out_eq q

theorem representative_endpoint (endp : E → V × V)
    (q : Quotient (edgeSetoid endp)) :
    endp (representative endp q) = endpoints endp q := by
  have h := representative_retract endp q
  exact congrArg (endpoints endp) h

#print axioms representative_retract
#print axioms representative_endpoint
end LeanMathProofs.Range1651_1700.N1671

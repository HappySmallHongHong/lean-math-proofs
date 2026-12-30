import Mathlib
/-! JCMCC131-02 Theorem 3.2 PDF p9: regular tripartite
self-complementary hypergraph construction for equal even parts.
Conditional necessary equality from pure complement degree equations. -/
namespace LeanMathProofs.Range1751_1800.N1792
def vertex (m : Nat) := Bool × Fin m
def edge {m : Nat} (x y z : vertex m) : Bool := Bool.xor (Bool.xor x.1 y.1) z.1
def flip {m : Nat} (x : vertex m) : vertex m := (!x.1,x.2)
theorem involution {m : Nat} (x : vertex m) : flip (flip x) = x := by cases x with | mk a i => cases a <;> rfl
theorem complement {m : Nat} (x y z : vertex m) : edge (flip x) y z = !edge x y z := by
  rcases x with ⟨a,i⟩;rcases y with ⟨b,j⟩;rcases z with ⟨c,k⟩;cases a <;> cases b <;> cases c <;> rfl
theorem unique_z_side {m : Nat} (x y : vertex m) (i : Fin m) : ∃! b : Bool, edge x y (b,i) = true := by
  rcases x with ⟨a,j⟩;rcases y with ⟨b,k⟩;cases a <;> cases b <;> simp [edge,ExistsUnique]
theorem necessary_pure {a b c s : Nat} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    (h1 : 2*s=b*c) (h2 : 2*s=a*c) (h3 : 2*s=a*b) : a=b ∧ b=c ∧ 2 ∣ a := by
  have ab : a=b := Nat.eq_of_mul_eq_mul_right hc (by omega)
  have bc : b=c := Nat.eq_of_mul_eq_mul_left ha (by omega)
  subst b;subst c
  refine ⟨rfl,rfl,?_⟩
  by_contra hn
  have odd : a%2=1 := by omega
  have hh := congrArg (fun t : Nat => t%2) h1
  simp [Nat.mul_mod,odd] at hh
#print axioms LeanMathProofs.Range1751_1800.N1792.involution
#print axioms LeanMathProofs.Range1751_1800.N1792.complement
#print axioms LeanMathProofs.Range1751_1800.N1792.unique_z_side
#print axioms LeanMathProofs.Range1751_1800.N1792.necessary_pure
end LeanMathProofs.Range1751_1800.N1792

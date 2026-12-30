import Mathlib
/-! Duvivier INTEGERS 26A (2026) A8 Lemma 1, p5. Exact quotient-equality graph local structure for distinct group elements; no global cardinality theorem. -/
namespace LeanMathProofs.Range1801_1850.N1848
variable {G : Type*} [Group G] {I : Type*}
def e (a : I → G) (x y : I × I) : Prop :=
  a x.1 * (a x.2)⁻¹ = a y.1 * (a y.2)⁻¹
theorem transpose (a : I → G) (x y : I × I) :
    e a x y ↔ e a (x.2,x.1) (y.2,y.1) := by
  unfold e
  constructor <;> intro h
  · have z := congrArg Inv.inv h
    simpa using z
  · have z := congrArg Inv.inv h
    simpa using z
theorem diagonal (a : I → G) (ha : Function.Injective a) (i j k : I) :
    e a (i,j) (k,k) ↔ i=j := by
  simp [e, mul_inv_eq_one, ha.eq_iff]
theorem same_row (a : I → G) (ha : Function.Injective a) (i j k : I) :
    e a (i,j) (i,k) ↔ j=k := by
  simp [e, ha.eq_iff]
theorem no_inverse_pair (a : I → G) (ha : Function.Injective a)
    (hG : ∀ g : G, g*g=1 → g=1) (i j : I) (hij : i≠j) :
    ¬ e a (i,j) (j,i) := by
  intro h
  have hi : a j * (a i)⁻¹ = (a i * (a j)⁻¹)⁻¹ := by simp
  have h' : a i * (a j)⁻¹ = (a i * (a j)⁻¹)⁻¹ := h.trans hi
  have z : (a i * (a j)⁻¹) * (a i * (a j)⁻¹) = 1 := calc
    _ = (a i * (a j)⁻¹) * (a i * (a j)⁻¹)⁻¹ :=
      congrArg (fun x => (a i * (a j)⁻¹) * x) h'
    _ = 1 := mul_inv_cancel _
  exact hij (ha (mul_inv_eq_one.mp (hG _ z)))
theorem clique_trans (a : I → G) (x y z : I × I) :
    e a x y → e a y z → e a x z := Eq.trans
#print axioms LeanMathProofs.Range1801_1850.N1848.transpose
#print axioms LeanMathProofs.Range1801_1850.N1848.diagonal
#print axioms LeanMathProofs.Range1801_1850.N1848.same_row
#print axioms LeanMathProofs.Range1801_1850.N1848.no_inverse_pair
#print axioms LeanMathProofs.Range1801_1850.N1848.clique_trans
end LeanMathProofs.Range1801_1850.N1848

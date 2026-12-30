import Mathlib
/-! INTEGERS 26A A19 Lemma1 k=4, printed pp6–7 Eq5. Explicit coefficient lattice basis and L1 minima for 2≤a≤b; no full sumset range theorem. -/
namespace LeanMathProofs.Range1851_1900.N1853
def x1 (a α : ℤ) := α*(1-a)
def x2 (a α β : ℤ) := α*(a-1)+β
def x3 (b α β : ℤ) := α-β*b
def x4 (b α β : ℤ) := -α+(b-1)*β
def norm (a b α β : ℤ) := |x1 a α|+|x2 a α β|+|x3 b α β|+|x4 b α β|
theorem constraints (a b α β : ℤ) :
    x1 a α+x2 a α β+x3 b α β+x4 b α β=0 ∧
    x2 a α β+((a-1)*(b-1)+1)*x3 b α β+((a-1)*(b-1)+a)*x4 b α β=0 := by
  constructor <;> simp [x1,x2,x3,x4] <;> ring
theorem recovery (a b α β : ℤ) :
    x1 a α+x2 a α β=β ∧ x3 b α β+b*(x1 a α+x2 a α β)=α := by
  simp [x1,x2,x3];constructor <;> ring
theorem lattice_span (a b w x y z : ℤ)
    (h1 : w+x+y+z=0)
    (h2 : x+((a-1)*(b-1)+1)*y+((a-1)*(b-1)+a)*z=0) :
    ∃ α β : ℤ, w=x1 a α ∧ x=x2 a α β ∧ y=x3 b α β ∧ z=x4 b α β := by
  let β:=w+x
  let α:=y+b*β
  refine ⟨α,β,?_,?_,?_,?_⟩
  · unfold x1 α β
    linear_combination ((a-1)*(b-1)+a)*h1-h2
  · unfold x2 α β
    linear_combination h2-((a-1)*(b-1)+a)*h1
  · unfold x3 α;ring
  · unfold x4 α β
    linear_combination h1
theorem zero_beta (a b α : ℤ) (ha : 2≤a) :
    norm a b α 0=2*a*|α| := by
  unfold norm x1 x2 x3 x4
  simp only [mul_zero,zero_mul,add_zero,sub_zero,abs_neg,abs_mul]
  rw [abs_of_nonpos (by omega : 1-a≤0),abs_of_nonneg (by omega : 0≤a-1)]
  ring
theorem norm_neg (a b α β : ℤ) : norm a b (-α) (-β) = norm a b α β := by
  unfold norm x1 x2 x3 x4
  rw [show -α * (1-a) = -(α*(1-a)) by ring,
      show -α*(a-1)+ -β = -(α*(a-1)+β) by ring,
      show -α - -β*b = -(α-β*b) by ring,
      show - -α+(b-1)* -β = -(-α+(b-1)*β) by ring]
  simp only [abs_neg]
theorem beta_nonneg_lower (a b α β : ℤ) (ha : 2≤a) (_hβ : 0≤β) :
    2*b*β ≤ norm a b α β := by
  unfold norm x1 x2 x3 x4
  have h2 := le_abs_self (α*(a-1)+β)
  have h3 := neg_le_abs (α-β*b)
  have h4 := le_abs_self (-α+(b-1)*β)
  by_cases hα : 0≤α
  · have h1 := neg_le_abs (α*(1-a))
    have hz : 0≤(a-2)*α := mul_nonneg (by omega) hα
    nlinarith
  · have h1 := le_abs_self (α*(1-a))
    nlinarith
theorem beta_lower (a b α β : ℤ) (ha : 2≤a) (hb : a≤b) (hβ : β≠0) :
    2*b ≤ norm a b α β := by
  by_cases h : 0≤β
  · have h1 := beta_nonneg_lower a b α β ha h
    have hh : 0≤b*(β-1) := mul_nonneg (by omega) (by omega)
    nlinarith
  · have h1 := beta_nonneg_lower a b (-α) (-β) ha (by omega)
    rw [norm_neg] at h1
    have hh : 0≤b*(-β-1) := mul_nonneg (by omega) (by omega)
    nlinarith
theorem witnesses (a b : ℤ) (ha : 2≤a) (hb : a≤b) :
    norm a b 1 0=2*a ∧ norm a b 0 1=2*b := by
  constructor
  · rw [zero_beta a b 1 ha]; norm_num
  · simp [norm,x1,x2,x3,x4,abs_of_nonneg (by omega : 0≤b-1),abs_of_nonneg (by omega : 0≤b)];omega
#print axioms LeanMathProofs.Range1851_1900.N1853.constraints
#print axioms LeanMathProofs.Range1851_1900.N1853.recovery
#print axioms LeanMathProofs.Range1851_1900.N1853.lattice_span
#print axioms LeanMathProofs.Range1851_1900.N1853.zero_beta
#print axioms LeanMathProofs.Range1851_1900.N1853.beta_lower
#print axioms LeanMathProofs.Range1851_1900.N1853.witnesses
end LeanMathProofs.Range1851_1900.N1853
